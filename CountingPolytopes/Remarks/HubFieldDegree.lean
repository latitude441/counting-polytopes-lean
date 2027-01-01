/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.State

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The field of the number `ω` of Section 8 has degree 55: the polynomial and its irreducibility

=== HAND PROOF
1. `R55` is a polynomial of degree 55 with integer coefficients, constant term 1 and leading coefficient -80. Put S(y) = 3^55 R55((y - 133)/3). This polynomial has integer coefficients (`S55`), and
   S(3t + 133) = 3^55 R55(t); Lean compares all coefficients (`S55_R55`).
2. S(0) is a prime number P with 118 digits. The proof is the test of Lucas (`luc`): a number p > 1 is prime if some a has a^(p-1) = 1 and a^((p-1)/q) ≠ 1 modulo p for each prime q that divides p - 1. The prime
   factors of p - 1 are proved to be prime in the same way, down to numbers below 10^6 (`pr0` to `pr20`).
3. P is larger than the sum of the absolute values of the other coefficients of S. So S has no complex zero z with |z| ≤ 1 (`dominant`).
4. S is irreducible over ℤ (`irr_of_prime`). Let S = g k. Then g(0) k(0) = ±P, so one factor, say g, has g(0) = ±1. If g is not constant, then the product of the absolute values of its complex zeros is
   |g(0)|/|leading coefficient| ≤ 1, so g has a zero z with |z| ≤ 1, against step 3. So g is constant, g = ±1.
5. By the lemma of Gauss S is irreducible over ℚ. If R55(ω) = 0, then S(3ω + 133) = 0. So ℚ(ω) = ℚ(3ω + 133) has degree 55 (`degree`).

=== STATEMENTS AND FIDELITY
Reader verdicts. `degree`: STRONGER than part (a) on the degree: each real zero of the list is allowed.
The statements and their definitions were read alone and then compared with the text of the proposition. The paper prints this text as Proposition 9.11.
Source: Proposition 9.11, the least field of the polytopes `ℋ_n` of Section 8, part (a), the degree; the polynomial is the list of coefficients in that proposition. The text proves the irreducibility modulo 283; the
proof here uses a prime value.
* R55 : the list of the coefficients, the entry number i belongs to ω^i. `evZ R55 w` is the value of the polynomial at w.
* degree : for each real zero w of the polynomial, ℚ(w) has degree 55 over ℚ. No hypothesis on the sign of w.
-/

open PT4 PT4.HubN Polynomial

namespace CountingPolytopes.HubField

/-! ## 1. Polynomials as lists of integers -/

/-- evaluates an integer before it is used -/
def force {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat 0 => k 0
  | .ofNat (n + 1) => k (.ofNat (n + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (n + 1))

theorem force_eq {α : Type} (z : ℤ) (k : ℤ → α) : force z k = k z := by
  rcases z with (_ | n) | (_ | n) <;> rfl

def addZ : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => force (x + y) fun z => z :: addZ a b

def smulZ (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: a => force (c * x) fun z => z :: smulZ c a

def mulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: a, b => addZ (smulZ x b) (0 :: mulZ a b)

/-- the composition `p(q)` -/
def compZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: l, q => addZ [c] (mulZ q (compZ l q))

def isZero : List ℤ → Bool
  | [] => true
  | x :: a => decide (x = 0) && isZero a

theorem ev_add (a b : List ℤ) (t : ℝ) : evZ (addZ a b) t = evZ a t + evZ b t := by
  induction a generalizing b with
  | nil => simp [addZ, evZ]
  | cons x a ih =>
    cases b with
    | nil => simp [addZ, evZ]
    | cons y b => simp only [addZ, force_eq, evZ, ih]; push_cast; ring

theorem ev_smul (c : ℤ) (a : List ℤ) (t : ℝ) : evZ (smulZ c a) t = c * evZ a t := by
  induction a with
  | nil => simp [smulZ, evZ]
  | cons x a ih => simp only [smulZ, force_eq, evZ, ih]; push_cast; ring

theorem ev_mul (a b : List ℤ) (t : ℝ) : evZ (mulZ a b) t = evZ a t * evZ b t := by
  induction a with
  | nil => simp [mulZ, evZ]
  | cons x a ih => simp only [mulZ, ev_add, ev_smul, evZ, ih]; push_cast; ring

theorem ev_comp (l q : List ℤ) (t : ℝ) : evZ (compZ l q) t = evZ l (evZ q t) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [compZ, ev_add, ev_mul, evZ, ih]; ring

theorem ev_zero {a : List ℤ} (h : isZero a = true) (t : ℝ) : evZ a t = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [isZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [evZ, h.1, ih h.2]

/-- two lists with the same difference to zero have the same values -/
theorem ev_eq {a b : List ℤ} (h : isZero (addZ a (smulZ (-1) b)) = true) (t : ℝ) : evZ a t = evZ b t := by
  have := ev_zero h t
  rw [ev_add, ev_smul] at this
  push_cast at this; linarith

/-- the polynomial of a list -/
noncomputable def pol : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * pol l

theorem aeval_pol {A : Type} [CommRing A] [Algebra ℤ A] (l : List ℤ) (a : ℤ) (z : A) : aeval z (pol (a :: l)) = (a : A) + z * aeval z (pol l) := by
  simp [pol]

theorem aeval_pol_real (l : List ℤ) (t : ℝ) : aeval t (pol l) = evZ l t := by
  induction l with
  | nil => simp [pol, evZ]
  | cons a l ih => rw [aeval_pol, ih]; rfl

theorem coeff_pol (l : List ℤ) (n : ℕ) : (pol l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [pol]
  | cons a l ih =>
    cases n with
    | zero => simp [pol]
    | succ n => rw [pol, coeff_add, coeff_C_succ, coeff_X_mul, ih, zero_add]; rfl

theorem natDegree_pol {l : List ℤ} {n : ℕ} (h : l.length = n + 1) (h0 : l.getD n 0 ≠ 0) : (pol l).natDegree = n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_) (le_natDegree_of_ne_zero (by rwa [coeff_pol]))
  rw [coeff_pol, List.getD_eq_default]; omega

/-! ## 2. Prime numbers -/

/-- `k ↦ k² b mod m`, with evaluation of `k` first -/
def sqm (m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (k + 1) % m * b % m

/-- `a ^ e` modulo `m` by repeated squaring -/
def pw (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => sqm m (if e % 2 = 0 then 1 else a) (pw m a f (e / 2))

theorem sqm_mod (m b k : ℕ) : sqm m b k ≡ k * k * b [MOD m] := by
  cases k with
  | zero => simp [sqm, Nat.ModEq]
  | succ k => exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)

theorem pw_mod (m a f e : ℕ) (h : e < 2 ^ f) : pw m a f e ≡ a ^ e [MOD m] := by
  induction f generalizing e with
  | zero => have : e = 0 := by simpa using h
            subst this; exact Nat.ModEq.refl _
  | succ f ih =>
    have i := ih (e / 2) (by rw [pow_succ] at h; omega)
    refine (sqm_mod _ _ _).trans (((i.mul i).mul_right _).trans ?_)
    rw [← pow_add]
    have e2 := Nat.div_add_mod e 2
    split_ifs with h0
    · rw [mul_one, show e / 2 + e / 2 = e by omega]
    · rw [← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-- the test of Lucas -/
theorem luc {p : ℕ} (a : ℕ) (L : List ℕ) (f : ℕ) (hp : 1 < p) (hf : p < 2 ^ f) (hL : ∀ q ∈ L, q.Prime) (hprod : L.prod = p - 1)
    (hc : (decide (pw p a f (p - 1) % p = 1) && L.all fun q => decide (pw p a f ((p - 1) / q) % p ≠ 1)) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have one : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
  refine lucas_primality p (a : ZMod p) ?_ fun q hq hd h => ?_
  · rw [← Nat.cast_pow, one, ZMod.natCast_eq_natCast_iff]
    refine (pw_mod p a f _ (by omega)).symm.trans ?_
    rw [Nat.ModEq, hc.1, Nat.mod_eq_of_lt hp]
  · rw [← hprod] at hd
    obtain ⟨r, hr, hqr⟩ := (Nat.Prime.prime hq).dvd_prod_iff.1 hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hL r hr)).1 hqr
    refine hc.2 q hr ?_
    rw [← Nat.cast_pow, one, ZMod.natCast_eq_natCast_iff] at h
    have := (pw_mod p a f _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).trans h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp] at this

theorem pr0 : Nat.Prime 1956953 :=
  luc 3 [2, 2, 2, 244619] 21 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr1 : Nat.Prime 1997557 :=
  luc 6 [2, 2, 3, 11, 37, 409] 21 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr2 : Nat.Prime 3561689 :=
  luc 3 [2, 2, 2, 13, 23, 1489] 22 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr3 : Nat.Prime 3913907 :=
  luc 2 [2, 1956953] 22 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr0, List.forall_mem_nil _⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr4 : Nat.Prime 4771939 :=
  luc 3 [2, 3, 795323] 23 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr5 : Nat.Prime 7123379 :=
  luc 2 [2, 3561689] 23 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr2, List.forall_mem_nil _⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr6 : Nat.Prime 10709683 :=
  luc 2 [2, 3, 67, 26641] 24 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr7 : Nat.Prime 32991643 :=
  luc 5 [2, 3, 3, 37, 49537] 25 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr8 : Nat.Prime 2163460081 :=
  luc 7 [2, 2, 2, 2, 3, 5, 19, 474443] 32 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr9 : Nat.Prime 2835104843 :=
  luc 2 [2, 199, 7123379] 32 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr5, List.forall_mem_nil _⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr10 : Nat.Prime 4380155257 :=
  luc 5 [2, 2, 2, 3, 433, 421493] 33 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr11 : Nat.Prime 37003558519 :=
  luc 7 [2, 3, 3, 31, 1801, 36821] 36 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr12 : Nat.Prime 41295598141868237 :=
  luc 2 [2, 2, 4771939, 2163460081] 56 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr4, List.forall_mem_cons.2 ⟨pr8, List.forall_mem_nil _⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr13 : Nat.Prime 23035994970000323677 :=
  luc 2 [2, 2, 3, 173, 3913907, 2835104843] 65 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr3, List.forall_mem_cons.2 ⟨pr9, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr14 : Nat.Prime 6311862621780088687499 :=
  luc 2 [2, 137, 23035994970000323677] 73 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr13, List.forall_mem_nil _⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr15 : Nat.Prime 105164994299489967640991 :=
  luc 7 [2, 5, 113, 137, 149, 123209, 37003558519] 77 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr11, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr16 : Nat.Prime 894269298805609624401525504187283 :=
  luc 2 [2, 397, 10709683, 105164994299489967640991] 110 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr6, List.forall_mem_cons.2 ⟨pr15, List.forall_mem_nil _⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr17 : Nat.Prime 446846292755476537854878391011704762935802401323602801468902770718803 :=
  luc 2 [2, 199, 6029, 32991643, 6311862621780088687499, 894269298805609624401525504187283] 229 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr7, List.forall_mem_cons.2 ⟨pr14, List.forall_mem_cons.2 ⟨pr16, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr18 : Nat.Prime 425703210076739892089482106528122386084379617063399558764882340017918161850428192501 :=
  luc 18 [2, 2, 3, 5, 5, 5, 5, 29, 4380155257, 446846292755476537854878391011704762935802401323602801468902770718803] 278 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr10, List.forall_mem_cons.2 ⟨pr17, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr19 : Nat.Prime 561670414678484018078131483710990714773095342120404044606667669782430970767453596676572670024671029047151 :=
  luc 6 [2, 3, 3, 5, 5, 71, 41295598141868237, 425703210076739892089482106528122386084379617063399558764882340017918161850428192501] 348 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr12, List.forall_mem_cons.2 ⟨pr18, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)

theorem pr20 : Nat.Prime 9918864991354186143363690192986717528925945808916139013135931547094401884275146429433033655504690313403998421833843131 :=
  luc 2 [2, 5, 11, 80369, 1997557, 561670414678484018078131483710990714773095342120404044606667669782430970767453596676572670024671029047151] 392 (by norm_num) (by decide +kernel) (List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨(by norm_num), List.forall_mem_cons.2 ⟨pr1, List.forall_mem_cons.2 ⟨pr19, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)
    (by norm_num) (by decide +kernel)
/-- the polynomial `R` of degree 55 for the number `ω`; the entry number `i` is the coefficient of `X ^ i` -/
def R55 : List ℤ := [1, 75, 1416, 10468, 110859, 2366535, 37551415, 425588278, 3781976655, 27920962915, 176148064605, 961465460656, 4571167672905, 19046771795999, 70024279271556,
  228741859160631, 668277195595237, 1755909124403500, 4167114257998463, 8956988442621377, 17457577839199067, 30834148052625999, 49217913517356222, 70605039645448106,
  90105002834235477, 100359535379530289, 93667256315823028, 65415438394450726, 17275741443400730, -41851212895513218, -98287384476239290, -138637727957513501,
  -154945544390743337, -147240370615399450, -122358969534118770, -90127684959757474, -59254664027155118, -34896260397559680, -18437260552099618, -8740826078261560,
  -3715147764073528, -1413228237436056, -479886297270492, -144958621658612, -38777565196920, -9134283065715, -1881042594985, -335568255206, -51252920291, -6599924586,
  -701920737, -59910905, -3934732, -185976, -5600, -80]

/-- the coefficients of `3⁵⁵ R((y - 133)/3)` as a polynomial in `y` -/
def S55 : List ℤ := [9918864991354186143363690192986717528925945808916139013135931547094401884275146429433033655504690313403998421833843131,
  -4231907921564253329300746889144163050730396817662888321446228846169103810568153349665365634507569347558368766728172395,
  886316612471154928072533252275132511956375787400908059991033999512784939363065489445791754926464259509600289015097705,
  -121453515305982900504562595932013403641266328725100305493536930511704182074348557489131329717897421203588726021062260,
  12246105171638023875047346777712048741739121281183778198296460497782469027010757242231525500029924365303750508012563,
  -968770578627624151159571962960826877196682145440046272551420628152391453921708851385361091048723578422643389371608,
  62609609784841637103807525502662501824228135893142697030933201031890211488014218040570787947119635606209134618992,
  -3398749279476586532765527000761747719100941874180665278820443993459010549115626263432668728690184979081714778148,
  158135554369413563667877981473655814042871849299589470355641639320878542499633124297266651596863616366990224485,
  -6403587317508725700166196500668579600775715611587067456150403067491301361619061648888044860590934292278538862,
  228401630541599743198153503306780486284970403610177893161920870725795437410429983675439417282083813927163568,
  -7244641205613869218722395105295774788471037234026798273009565340974790267248775902870663119668994829925140,
  205952102992002801637758123368282827244838830189519038994355626277901496344246779667207412658108741640626,
  -5281406054026725959476438348190855166820410474198812861342250755533094542175076443317896543481149189552,
  122831450348259842773509606745286312789023300055544735931076483978363032715902896856729582295952287349,
  -2602685641386731569829051749767206086623127665562895487333764369976397538524711987067593423163084058,
  50438511587989254580493051584981535582911965618667372237605708988159124818754620739695569758794641,
  -896932387672375758870020084102645642976117573813698557273637343205682328207294792426522985651899,
  14676888508520082231381011702698397678958385375852332321707133659071260981824530442740604096571,
  -221527153981940391708587395542103910227925600808050287250220355670860961128979823762663803625,
  3090481762203678014772108585438473249208420187968637838144340237818142512597554897140556719,
  -39919373280718556530266577511942060835668248745563322508077818217830509682135532897368782,
  478113492822453857413750597057929055013707923526595070029833529558571391376011131889395,
  -5316069146196533198872257121914274860132264121803204874746221315933748575077600466715,
  54926956729264881522851385306501054425027788746356524342336191507339752979517490841, -527771889661138055695171575566361380755051636802193071601575625675668021990691474,
  4718633370409193194365273416099947782405800919824532427870642867589544057784701, -39269535646415375208984652476419506544468785518019204810597257223331034948511,
  304259724915081894843932119433325403687208258139714166240295038597909767637, -2194737172261520245878767987806373073359262624796556781991706846499545601,
  14736374641071137624886286221107520154182584601689600473723622903314239, -92068048526104037767832665793414826702447541715641546959477428490609,
  534926688489086934211500822497517285708161320222553687634854899326, -2888128339719744337060801883938804872308810263511426756750632728,
  14476147536521350132335061517421024589980412313638812820143057, -67279318292567749785719147250499442111990312459088050339853,
  289515051875379549711966353678909417740449570557708925180, -1151516029541993125150959920525369843923636940767689573,
  4224651647212260986535810803339037817830044604259983, -14262393652319815610544749394192679572433724487306, 44182974507966978198818646004217248220641077264,
  -125184447053136145405701646454582725509180675, 323148963700236829264093508927748357961305, -756549022028857979067222493564782845874,
  1597757825770130864108858229452098008, -3024283279768562665124380384970259, 5090754413955824173029610773039, -7547977620976367441924454114, 9740238322506554995603551,
  -10773289309631789177919, 10009053752696110476, -7597016992386009, 4524149090052, -1982469384, 568400, -80]
/-! ## 3. A polynomial with a large prime constant term is irreducible -/

theorem one_lt_prod {s : Multiset ℂ} (h : ∀ a ∈ s, 1 < ‖a‖) : 1 ≤ ‖s.prod‖ ∧ (s ≠ 0 → 1 < ‖s.prod‖) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)).1
    have : 1 < ‖(a ::ₘ s).prod‖ := by rw [Multiset.prod_cons, norm_mul]; nlinarith
    exact ⟨this.le, fun _ => this⟩

/-- a factor with constant term `±1` and without a zero in the unit disc is a unit -/
theorem unit_of {g : ℤ[X]} (h0 : (g.coeff 0).natAbs = 1) (h : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z g ≠ 0) : IsUnit g := by
  have g0 : g ≠ 0 := by rintro rfl; simp at h0
  by_cases d : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero d]
    exact (Int.isUnit_iff_natAbs_eq.2 h0).map C
  exfalso
  have inj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have sp : (g.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have e := congrArg norm sp.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have rt : ∀ a ∈ (g.map (algebraMap ℤ ℂ)).roots, 1 < ‖a‖ := fun a ha => by
    by_contra hn
    refine h a (not_lt.1 hn) ?_
    have := (mem_roots'.1 ha).2
    rwa [IsRoot.def, eval_map_algebraMap] at this
  have ne : (g.map (algebraMap ℤ ℂ)).roots ≠ 0 := by
    intro hr
    have := sp.natDegree_eq_card_roots
    rw [hr, natDegree_map_eq_of_injective inj] at this
    exact d (by simpa using this)
  have h1 := (one_lt_prod rt).2 ne
  have n1 : ‖(g.map (algebraMap ℤ ℂ)).coeff 0‖ = 1 := by
    rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, h0]; simp
  have n2 : 1 ≤ ‖(g.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective inj, algebraMap_int_eq, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 g0)
  rw [n1] at e
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at e
  nlinarith

theorem irr_of_prime {S : ℤ[X]} (hp : (S.coeff 0).natAbs.Prime) (h : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z S ≠ 0) : Irreducible S := by
  refine ⟨fun hu => ?_, fun {g k} e => ?_⟩
  · obtain ⟨r, hr, e⟩ := isUnit_iff.1 hu
    rw [← e, coeff_C_zero, Int.isUnit_iff_natAbs_eq.1 hr] at hp
    exact Nat.not_prime_one hp
  · have hg : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z g ≠ 0 := fun z hz h0 => h z hz (by rw [e, map_mul, h0, zero_mul])
    have hk : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z k ≠ 0 := fun z hz h0 => h z hz (by rw [e, map_mul, h0, mul_zero])
    rw [e, mul_coeff_zero, Int.natAbs_mul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inr (unit_of h1 hk)
    · exact Or.inl (unit_of h1 hg)

/-- the sum of the absolute values -/
def sabs : List ℤ → ℕ
  | [] => 0
  | a :: l => a.natAbs + sabs l

theorem norm_pol (l : List ℤ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖aeval z (pol l)‖ ≤ sabs l := by
  induction l with
  | nil => simp [pol, sabs]
  | cons a l ih =>
    rw [aeval_pol]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_intCast, sabs, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    have := mul_le_mul hz ih (norm_nonneg _) zero_le_one
    linarith

theorem dominant {a : ℤ} {l : List ℤ} (h : sabs l < a.natAbs) {z : ℂ} (hz : ‖z‖ ≤ 1) : aeval z (pol (a :: l)) ≠ 0 := by
  intro h0
  rw [aeval_pol] at h0
  have e : ‖(a : ℂ)‖ = ‖z * aeval z (pol l)‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at e
  have h1 := mul_le_mul hz (norm_pol l hz) (norm_nonneg _) zero_le_one
  have h2 : (sabs l : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast h
  linarith

/-- `S55` is irreducible over the integers -/
theorem S55_irr : Irreducible (pol S55) := by
  refine irr_of_prime ?_ fun z hz => dominant (by decide +kernel) hz
  rw [coeff_pol]; exact pr20

/-! ## 4. The degree -/

/-- a zero of `S55` and one of `R55` -/
theorem S55_R55 (t : ℝ) : evZ S55 (3 * t + 133) = 3 ^ 55 * evZ R55 t := by
  have h := ev_eq (a := compZ S55 [133, 3]) (b := smulZ (3 ^ 55) R55) (by decide +kernel) t
  rw [ev_comp, ev_smul] at h
  have e : evZ [133, 3] t = 3 * t + 133 := by simp only [evZ]; push_cast; ring
  rw [e] at h
  rw [h]; congr 1; norm_num

open IntermediateField in
/-- **The degree 55.** Each real zero of `R55` generates a field of degree 55 over `ℚ`. -/
theorem degree {w : ℝ} (h : evZ R55 w = 0) : Module.finrank ℚ ℚ⟮w⟯ = 55 := by
  have e : ℚ⟮w⟯ = ℚ⟮3 * w + 133⟯ := by
    have h3 : (3 : ℝ) ∈ ℚ⟮3 * w + 133⟯ := ofNat_mem _ 3
    have h133 : (133 : ℝ) ∈ ℚ⟮3 * w + 133⟯ := ofNat_mem _ 133
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have := div_mem (sub_mem (mem_adjoin_simple_self ℚ (3 * w + 133)) h133) h3
      rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this
    · exact add_mem (mul_mem (ofNat_mem _ 3) (mem_adjoin_simple_self ℚ w)) (ofNat_mem _ 133)
  have dg : (pol S55).natDegree = 55 := natDegree_pol rfl (by decide)
  have prim : (pol S55).IsPrimitive := S55_irr.isPrimitive (by rw [dg]; norm_num)
  have irr : Irreducible ((pol S55).map (Int.castRingHom ℚ)) := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).1 S55_irr
  have root : aeval (3 * w + 133) ((pol S55).map (Int.castRingHom ℚ)) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_pol_real, S55_R55, h, mul_zero]
  have mp := minpoly.eq_of_irreducible irr root
  have int : IsIntegral ℚ (3 * w + 133) := isAlgebraic_iff_isIntegral.1 ⟨_, irr.ne_zero, root⟩
  rw [e, adjoin.finrank int, ← mp, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 irr.ne_zero)), natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, dg]

end CountingPolytopes.HubField
