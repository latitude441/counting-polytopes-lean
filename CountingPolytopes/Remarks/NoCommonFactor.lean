/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.TableObjects

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 9.2 of "Projective uniqueness and the number of convex polytopes": the coordinates of each of the 46 vectors have no common factor

=== HAND PROOF
Let `c₁, …, c₅` be the coordinates of one of the vectors and let `g ∈ ℤ[x, P, Y, u]` divide all of them. Substitute `x = a₁s + b₁`, `P = a₂s + b₂`, `Y = a₃s + b₃`, `u = a₄s + b₄`, with integers `a_i, b_i`. This is a ring homomorphism `φ` to `ℤ[s]`,
and `deg φ(q) ≤ deg q` for the total degree. We select the integers such that three things are true. (1) One coordinate `c_j ≠ 0` has `deg φ(c_j) = deg c_j`. (2) There are `A_i ∈ ℤ[s]` with `∑ A_i φ(c_i) = N`, an integer that is not 0.
(3) The coefficients of `φ(c₁), …, φ(c₅)` together have the greatest common divisor 1. Let `c_j = g h`. By (1), `deg φ(g) + deg φ(h) = deg g + deg h`, so `deg φ(g) = deg g`. By (2), `φ(g)` divides `N`, so `deg φ(g) = 0`. So `g` is an integer. By (3) it
is `1` or `-1`. The list `certs` has the integers and the polynomials `A_i` for each vector. (1), (2) and (3) are computations with integers, and the kernel of Lean does them. This is a finite check of 46 given vectors, not of a general statement.

=== FIDELITY
Printed text (Section 9.2): "all 46 vectors and forms are polynomial vectors in the four numbers x,u,P,Y. We take the coordinates without common factor. [...] The file table21.txt gives all of them."
Lean: `W` (module `TableObjects`) is the table of that file. `pol p` is the polynomial with integer coefficients that the term `p` describes; `X 0, X 1, X 2, X 3` are `x, P, Y, u`, and `aeval_pol` says that the value of `pol p` is the value `ev r p` that the
statements on the 46 objects use. `no_common_factor`: a polynomial with integer coefficients that divides the five coordinates of one of the 46 vectors is a unit, that is, `1` or `-1`. So there is no common factor of positive degree and no common integer factor.
Reader verdicts:
- `CountingPolytopes.NoCommonFactor.no_common_factor`: SAME, Section 9.2, "without common factor": All 46 vectors have only the common factors 1 and -1.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

open PT4 PT4.T21 PT4.T21.H CountingPolytopes.SixPrinted

namespace CountingPolytopes.NoCommonFactor

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- the polynomial that a term describes -/
noncomputable def pol : H → MvPolynomial ℕ ℤ
  | .c a => MvPolynomial.C a
  | .h a b => MvPolynomial.rename Nat.succ (pol a) + MvPolynomial.X 0 * pol b

theorem aeval_pol (p : H) : ∀ r : ℕ → ℝ, MvPolynomial.aeval r (pol p) = ev r p := by
  induction p with
  | c a => intro r; simp [pol, ev]
  | h a b iha ihb =>
    intro r
    rw [pol, map_add, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X, ihb, ev, ← iha]
    rfl

/-! ### Polynomials in one variable as lists -/

/-- the polynomial of a list of coefficients -/
noncomputable def toP : List Int → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * toP l
def addL : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q
def sclL (k : Int) (l : List Int) : List Int := l.map (k * ·)
def mulL : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addL (sclL a q) (0 :: mulL p q)

theorem toP_add : ∀ p q, toP (addL p q) = toP p + toP q
  | [], q => by simp [addL, toP]
  | a :: p, [] => by simp [addL, toP]
  | a :: p, b :: q => by simp only [addL, toP, toP_add p q, map_add]; ring

theorem toP_scl (k : Int) : ∀ l, toP (sclL k l) = Polynomial.C k * toP l
  | [] => by simp [sclL, toP]
  | a :: l => by
    have := toP_scl k l
    rw [sclL] at this
    simp only [sclL, List.map_cons, toP, this, map_mul]; ring

theorem toP_mul : ∀ p q, toP (mulL p q) = toP p * toP q
  | [], q => by simp [mulL, toP]
  | a :: p, q => by simp only [mulL, toP_add, toP_scl, toP, toP_mul p q, map_zero]; ring

theorem coeff_toP : ∀ (l : List Int) (n : ℕ), (toP l).coeff n = l.getD n 0
  | [], n => by simp [toP]
  | a :: l, 0 => by simp [toP]
  | a :: l, n + 1 => by rw [toP, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, coeff_toP l n]; simp

/-! ### The substitution of a line -/

/-- the substitution of the numbers `a_n s + b_n` -/
noncomputable def sub (l : List (Int × Int)) : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial ℤ := MvPolynomial.aeval fun n => toP [(l.getD n (0, 0)).2, (l.getD n (0, 0)).1]
/-- the same on terms -/
def line : List (Int × Int) → H → List Int
  | _, .c a => [a]
  | l, .h a b => addL (line l.tail a) (mulL [(l.getD 0 (0, 0)).2, (l.getD 0 (0, 0)).1] (line l b))

theorem sub_pol (p : H) : ∀ l, sub l (pol p) = toP (line l p) := by
  induction p with
  | c a => intro l; simp [pol, sub, line, toP]
  | h a b iha ihb =>
    intro l
    have e : sub l (MvPolynomial.rename Nat.succ (pol a)) = sub l.tail (pol a) := by
      rw [sub, MvPolynomial.aeval_rename, sub]
      congr 2
      funext n
      cases l <;> simp
    have f : sub l (MvPolynomial.X 0) = toP [(l.getD 0 (0, 0)).2, (l.getD 0 (0, 0)).1] := by rw [sub, MvPolynomial.aeval_X]
    rw [pol, map_add, map_mul, e, f, iha, ihb, line, toP_add, toP_mul]

theorem sub_deg (l : List (Int × Int)) (q : MvPolynomial ℕ ℤ) : (sub l q).natDegree ≤ q.totalDegree := by
  have := MvPolynomial.aeval_natDegree_le (n := 1) q le_rfl (fun n => toP [(l.getD n (0, 0)).2, (l.getD n (0, 0)).1]) fun n => by
    simp only [toP, mul_zero, add_zero]
    compute_degree
  simpa [sub] using this

/-- a bound for the total degree -/
def td : H → ℕ
  | .c _ => 0
  | .h a b => if isZ b then td a else max (td a) (1 + td b)

theorem pol_isZ (p : H) (h : isZ p = true) : pol p = 0 := by
  induction p with
  | c a => simp only [isZ, decide_eq_true_eq] at h; simp [pol, h]
  | h a b iha ihb => simp only [isZ, Bool.and_eq_true] at h; simp [pol, iha h.1, ihb h.2]

theorem td_le (p : H) : (pol p).totalDegree ≤ td p := by
  induction p with
  | c a => show (MvPolynomial.C a).totalDegree ≤ 0; rw [MvPolynomial.totalDegree_C]
  | h a b iha ihb =>
    rw [pol, td]
    have ha := (MvPolynomial.totalDegree_rename_le Nat.succ (pol a)).trans iha
    split_ifs with h
    · rw [pol_isZ b h, mul_zero, add_zero]; exact ha
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le_max ha ((MvPolynomial.totalDegree_mul _ _).trans ?_))
      rw [MvPolynomial.totalDegree_X]
      omega

/-! ### The test -/

/-- the sum of the products -/
def comb : List (List Int) → List (List Int) → List Int
  | a :: A, q :: Q => addL (mulL a q) (comb A Q)
  | _, _ => []

theorem dvd_comb {g : Polynomial ℤ} : ∀ (A Q : List (List Int)), (∀ q ∈ Q, g ∣ toP q) → g ∣ toP (comb A Q)
  | [], Q, _ => by simp [comb, toP]
  | a :: A, [], _ => by simp [comb, toP]
  | a :: A, q :: Q, hy => by
    rw [comb, toP_add, toP_mul]
    exact dvd_add ((hy q List.mem_cons_self).mul_left _) (dvd_comb A Q fun q' hq => hy q' (List.mem_cons_of_mem _ hq))

/-- the list is a constant that is not 0 -/
def isN : List Int → Bool
  | [] => false
  | a :: l => decide (a ≠ 0) && l.all fun b => decide (b = 0)

theorem toP_zero : ∀ l : List Int, (l.all fun b => decide (b = 0)) = true → toP l = 0
  | [], _ => rfl
  | a :: l, hy => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hy
    rw [toP, hy.1, toP_zero l hy.2]; simp

/-- the greatest common divisor of the entries -/
def gcdL : List Int → ℕ
  | [] => 0
  | a :: l => Nat.gcd a.natAbs (gcdL l)

theorem dvd_gcdL {k : ℕ} : ∀ l : List Int, (∀ a ∈ l, k ∣ a.natAbs) → k ∣ gcdL l
  | [], _ => dvd_zero _
  | a :: l, hy => Nat.dvd_gcd (hy a List.mem_cons_self) (dvd_gcdL l fun b hb => hy b (List.mem_cons_of_mem _ hb))

/-- the three conditions of the hand proof -/
def good (cs : List H) (t : List (Int × Int) × List (List Int)) : Bool :=
  (cs.any fun q => decide ((line t.1 q).getD (td q) 0 ≠ 0)) && isN (comb t.2 (cs.map (line t.1))) && decide (gcdL ((cs.map (line t.1)).flatten) = 1)

/-- The three conditions show that there is no common factor. -/
theorem unit_of_good {cs : List H} {t : List (Int × Int) × List (List Int)} (e : good cs t = true) {g : MvPolynomial ℕ ℤ} (hg : ∀ q ∈ cs, g ∣ pol q) : IsUnit g := by
  simp only [good, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨p, hp, h1⟩, h2⟩, h3⟩ := e
  have dv : ∀ q ∈ cs, sub t.1 g ∣ toP (line t.1 q) := fun q hq => by rw [← sub_pol]; exact map_dvd _ (hg q hq)
  -- the degree of the image of `g` is 0
  have d0 : (sub t.1 g).natDegree = 0 := by
    have k := dvd_comb t.2 (cs.map (line t.1)) (g := sub t.1 g) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact dv p hp
    revert h2 k
    cases comb t.2 (cs.map (line t.1)) with
    | nil => intro h2; simp [isN] at h2
    | cons a l =>
      intro h2 k
      simp only [isN, Bool.and_eq_true, decide_eq_true_eq] at h2
      rw [toP, toP_zero l h2.2, mul_zero, add_zero] at k
      have := Polynomial.natDegree_le_of_dvd k (by simpa using h2.1)
      rw [Polynomial.natDegree_C] at this
      omega
  -- so the degree of `g` is 0
  have t0 : g.totalDegree = 0 := by
    obtain ⟨h, hh⟩ := hg p hp
    have n1 : sub t.1 (pol p) ≠ 0 := by
      intro z
      rw [sub_pol] at z
      rw [← coeff_toP, z] at h1
      simp at h1
    have n2 : td p ≤ (sub t.1 (pol p)).natDegree := by
      rw [sub_pol]; exact Polynomial.le_natDegree_of_ne_zero (by rw [coeff_toP]; exact h1)
    have n3 := td_le p
    have n4 : pol p ≠ 0 := by rintro z; rw [z, map_zero] at n1; exact n1 rfl
    rw [hh] at n1 n2 n3 n4
    rw [map_mul] at n1 n2
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul n1) (right_ne_zero_of_mul n1), d0] at n2
    rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul n4) (right_ne_zero_of_mul n4)] at n3
    have := sub_deg t.1 h
    omega
  -- the integer
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = MvPolynomial.C k := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 t0⟩
  subst hk
  have k1 : k.natAbs ∣ 1 := by
    rw [← h3]
    refine dvd_gcdL _ fun a ha => ?_
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
    have := dv q hq
    rw [sub, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.C_dvd_iff_dvd_coeff] at this
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hal
    have := this n
    rw [coeff_toP, List.getD_eq_getElem _ _ hn] at this
    exact Int.natAbs_dvd_natAbs.2 this
  exact (Int.isUnit_iff_natAbs_eq.2 (Nat.dvd_one.1 k1)).map MvPolynomial.C

/-! ### The 46 vectors -/

/-- the numbers `(a_i, b_i)` for `x, P, Y, u`, and the polynomials `A₁, …, A₅` (coefficients in ascending order), for each of the 46 vectors -/
def certs : List (List (Int × Int) × List (List Int)) := [
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[], [], [], [], [1]]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[1], [], [], [], []]),
  ([(1, -1), (1, 0), (0, -1), (-1, 0)], [[-835024608, -4668656076, 5125333868, 41959426685, -49671764588, -151988101712, 319245748409, 72493801651, -809880417670, 910957183278, 223620280829, -1808677453545, 2164309041769, -849658369042, -727994738329, 1304288454962, -981845949436, 460774815596, -139556536452, 25023992768, -2010960336], [2504862144, 11500550424, -26876619648, -112364644275, 231774007395, 450562296461, -1279420681380, -459036743579, 3846650208778, -2562662520119, -4532572845181, 8564095319386, -3388233813747, -5545606061836, 9919578068917, -8303101789940, 4489915517998, -1657873782772, 407249477248, -60102787216, 4021920672], [], [120540, -61740], []]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[], [], [], [1], []]),
  ([(-1, -1), (-1, 0), (-1, 2), (2, 1)], [[-904273344, 47257989238, 1236393401916, 11648536190982, 61048900016378, 203415985808692, 452227708073888, 666131516420716, 584637972608060, 125609222680144, -414146542115716, -643900720845008, -505564037651832, -246823288135712, -75685842939072, -13433274460800, -1058564571264], [23364282123, 832794691049, 11483580868089, 85621033203105, 406379638021956, 1339221598348712, 3218301682141016, 5798175671983272, 7945555275047388, 8325736660570458, 6657205356104900, 4024343041606708, 1806014412730408, 582947941582976, 127995126408192, 17138250460224, 1058564571264], [], [896544512, 525560576], []]),
  ([(1, 2), (0, -1), (0, 1), (2, 1)], [[21525, -39412, -14923, 12214, 2002, -18628, -10700], [-45156, 82742, 44631, -50799, 13854, 40028, 10700], [], [], []]),
  ([(1, 0), (0, -1), (1, -1), (-1, 0)], [[], [1, -1], [], [0, 0, 1], []]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[], [1], [], [], []]),
  ([(-1, 1), (0, -1), (2, 2), (2, 0)], [[], [1], [], [-1], []]),
  ([(-1, 2), (0, 2), (2, 0), (1, 2)], [[-2, 2, 1, -1], [0, -4, 0, 2], [], [4], []]),
  ([(-1, 0), (2, 0), (0, 1), (-1, 1)], [[1], [-2], [], [], []]),
  ([(1, 0), (1, 1), (2, 1), (1, 2)], [[-2, -10, 11, -1, -1], [4, 20, -22, 2, 2], [], [10, -2, -2], []]),
  ([(2, 0), (2, 1), (2, 0), (-1, 2)], [[-595840, 893760, -18917920, 80483176, -63916256, 14166696], [], [], [600809, 26418073, -30795294, -75844006, 70999604, -14166696], []]),
  ([(-1, 1), (0, 2), (2, 1), (1, 1)], [[], [12, -11, 8, -1, -2], [-16, 12, -10, 0, 2], [6, 2], []]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[], [], [1], [], []]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[1], [], [], [], []]),
  ([(2, -1), (1, 0), (2, 0), (2, 2)], [[], [-4, 4], [], [1, 2], []]),
  ([(1, -1), (1, 0), (0, 0), (-1, -1)], [[], [39, -93, -144, -17, 17], [], [-42, -1, 76, 0, -17], []]),
  ([(-1, 0), (0, -1), (-1, 0), (1, -1)], [[-17, -28, -71, 12, 43, 109, -136, 38], [-36, -55, 60, 113, -36, -177, 155, -38], [], [18], []]),
  ([(2, 1), (1, 2), (2, 2), (1, 1)], [[], [28, -64, 112], [-35, 80, -140], [-4, 8], []]),
  ([(1, 1), (0, 1), (0, 1), (2, -1)], [[], [-499085502725360, 1809238627610218, 635031389570038, -6282985134055159, 2533581748978162, 5338111602244319, -3182707685144634, -866376720774716, 511380174343860], [], [-5717249929908, 0, 668586755069328, 1036429891437258, -1737894269659999, -990964460450824, 1603106650007390, -972687294894272, 735199620811220, -204552069737544], []]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[], [], [1], [], []]),
  ([(1, -1), (2, 0), (0, 0), (2, -1)], [[-60, 5, 48, -22], [-37, -38, 118, -44], [], [], []]),
  ([(2, 1), (0, 2), (1, 2), (0, 0)], [[1], [], [], [1, 1], []]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[], [], [1], [], []]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[1], [], [], [], []]),
  ([(2, -1), (0, 2), (2, 1), (2, 0)], [[1], [1], [], [], []]),
  ([(1, 1), (0, 1), (1, 2), (-1, 0)], [[], [19, -4, 32], [], [], [15, 9, 31, 10, 16]]),
  ([(0, 0), (0, 0), (0, 0), (0, 0)], [[1], [], [], [], []]),
  ([(1, 1), (1, 1), (1, 2), (1, 2)], [[-4, -8], [], [-1, -12, -14, -4], [], []]),
  ([(-1, 0), (0, 0), (1, -1), (1, 1)], [[], [290, 1071, 2056, 2019, 748], [], [], [-4, 20, -342, -693, -1089, -729, -374]]),
  ([(2, 1), (0, -1), (2, 2), (1, 1)], [[], [], [], [1], [1]]),
  ([(1, 0), (2, 1), (-1, 1), (0, -1)], [[], [], [1], [], []]),
  ([(-1, -1), (0, 2), (0, -1), (-1, 0)], [[], [], [], [16, 4, 5], [7, -1, 5]]),
  ([(0, 1), (0, -1), (1, 1), (2, 2)], [[1], [], [], [], []]),
  ([(1, 1), (-1, -1), (1, 2), (2, -1)], [[7, -4], [], [1, 4], [], []]),
  ([(2, 1), (1, 0), (1, 1), (2, 2)], [[-765, 25838, -21174, -111492, -88200, -20512], [], [], [18231, -7848, -122982, -140760, -46152], []]),
  ([(2, 1), (0, 2), (1, 1), (1, 1)], [[], [120, -1789, -988, 124, 1184, 1492, 2032], [1369, -280, -2140, -2360, 668, 2000, 2032], [], []]),
  ([(1, 1), (-1, -1), (0, -1), (-1, 0)], [[], [-327334628, -2173202824, -6408115484, -11433146097, -13647710340, -11057624897, -5792647389, -1432740848, 297656074, 341402210, 85305908], [-5280, -163622434, -923146618, -2525875515, -4453817685, -5545925846, -5051418367, -3386553081, -1620254804, -512014026, -85305908], [], []]),
  ([(1, 2), (0, 1), (1, 2), (-1, 0)], [[], [], [27, 56, 58, 30, 8], [], [11, 64, 147, 172, 118, 46, 8]]),
  ([(-1, 1), (-1, -1), (1, 0), (1, 0)], [[-193946025167476433753533, 2889076258259895000124373, -10298343122146305022086540, 19304824971726777226630487, -27063665330558383593091336, 27727008903850504831220477, -23085108155942100671337139, 12766707700387115708961691, -5541836134250088584915435, 964317021083475976727659, 11613996435188265392570, -66147060938431244740112], [], [-8125887652862116222800, -85321820355052220339400, -871382365680248782763666, 2615567545455457397984565, -5297590966818451810188292, 6564801681159936948589344, -5989170238754996168328122, 3873187788842982805337216, -1318542998853276817843238, 52905032208665353505909, 553649201860568898106536, -221669175685670265005476, 132294121876862489480224], [], []]),
  ([(1, -1), (0, 0), (-1, 0), (1, 0)], [[33, -31, 7], [], [], [], [32, -51, 21]]),
  ([(2, 0), (0, -1), (1, 2), (1, 1)], [[340747979600477055007, -802323274635522677311, 698946950050188142318, 936313815155041166016, -11828931442829660662050, 1146430760040423810701, 12108272020095915052360, -5823450112317994824574, -3803787834480139822732, 2291669502326237138640], [], [], [12141464084671922000, -217047432996424768338, -2351738741069368758797, -3425065231138158428595, 102915103422912937699, 3881625767568991668627, -566554028728440743682, -4448189876408660300094, 716931211299495200484, 1493047718569517932800, -611111867286996570304], []]),
  ([(-1, 1), (1, 2), (0, -1), (1, 1)], [[-39133207691388, -84198418206890, -48564905137674, -6224959038761, 55336360726963, 148361997567046, 252484959598133, 72741148477543, 32163575934461, -13759755467325, -230565727222242, -101270181921052, -137889837792983, -132413225776121, 289735452921957, 14163359970538, -132257157652861, 205641296132282, 1185056056954, -139403345759964, 14938544661320, 36590213132880, -9545911699072], [-33954252800, -29709971200], [], [], [57297801600, 19297091964094, -15803738563237, -16071682179875, 46733522269196, -16091870769790, -93172748784249, 51632368295574, 93720912529033, -260607695477706, 135145522004679, 327628488386299, -423057518773252, 113200563734452, 325377369539963, -413602263292394, 15767720262371, 223348814187478, -158782083111668, -9064348683620, 96323125702636, -29253739639584, -22271345584272, 9545911699072]]),
  ([(-1, 0), (1, 0), (1, 1), (1, -1)], [[192, -16, 11, -46, 160, -1, -67, 8, 4], [-30, -6], [], [], [144, 162, -16, -27, 76, 146, -59, -57, 12, 4]]),
  ([(-1, 2), (2, 0), (2, -1), (-1, 0)], [[], [], [1], [], [4, 1]])]

/-- the five coordinates -/
def crd (w : HV) : List H := [w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2]

theorem all_good : (List.range 46).all (fun i => good (crd (W.getD i zeroV)) (certs.getD i ([], []))) = true := by decide +kernel

/-- **The coordinates of each of the 46 vectors have no common factor.** -/
theorem no_common_factor : W.length = 46 ∧ ∀ w ∈ W, ∀ g : MvPolynomial ℕ ℤ,
    g ∣ pol w.1 → g ∣ pol w.2.1 → g ∣ pol w.2.2.1 → g ∣ pol w.2.2.2.1 → g ∣ pol w.2.2.2.2 → IsUnit g := by
  have len : W.length = 46 := by decide +kernel
  refine ⟨len, fun w hw g h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have := List.all_eq_true.1 all_good i (List.mem_range.2 (len ▸ hi))
  rw [List.getD_eq_getElem _ _ hi] at this
  refine unit_of_good this fun q hq => ?_
  simp only [crd, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption

end CountingPolytopes.NoCommonFactor

#print axioms CountingPolytopes.NoCommonFactor.aeval_pol
#print axioms CountingPolytopes.NoCommonFactor.no_common_factor
