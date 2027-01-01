/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CountingPolytopes.Remarks.SecondConstruction
public import Mathlib.NumberTheory.Bertrand

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The products of two simplices do not give every small excess

"Projective uniqueness and the number of convex polytopes", Section 7, "The excess". The printed sentences are:

"The product of simplices of dimensions $a$ and $b$ is the dual of their direct sum. So it is projectively
unique; it has dimension $a+b$ and excess $ab$. In small dimensions the products do not give every small
excess, and a second construction supplies the missing ones."

=== HAND PROOF
The hand proof of each theorem is in the comment before it. In short: the product has the excess `a b`. A prime
`p` is `a b` only for `a + b = p + 1`. So the products of dimension at most 7 do not have the excesses 7 and 11,
and they have the other excesses from 1 to 12. The second construction has the excess `a b - 1`, and `(2, 4)` and
`(3, 4)` give 7 and 11.

=== FIDELITY
Reading of "small": the next two paragraphs of the print treat the excesses 1 to 12 in dimensions at
most 7. "The products" are the products of two simplices of the sentence before. No published theorem is assumed.
Reader verdicts:
- `CountingPolytopes.ProductsMissExcess.product_excesses_to_twelve`: STRONGER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": Of the excesses 1 to 12, the products with a+b <= 7 give all but 7 and 11. The paper does not print the list 7, 11. The excess is written as the number ab, and no polytope is named.
- `CountingPolytopes.ProductsMissExcess.products_miss_seven_eleven`: STRONGER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": In dimension at most 7 the products, and the pyramids over them, do not have the excesses 7 and 11. Added: the two values, the bound 7 and the pyramids. It counts vertices and dimensions.
- `CountingPolytopes.ProductsMissExcess.products_miss_an_excess`: STRONGER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": The same for each bound D >= 1, with a missing number e, D < e <= 2D. For D <= 7 the number e = 2D is larger than each product, so for these D this theorem alone shows no gap; the two theorems above do.
- `CountingPolytopes.ProductsMissExcess.second_supplies_missing`: WEAKER, Section 7, "In small dimensions the products do not give every small excess, and a second construction supplies the missing ones": Projectively unique polytopes with the excess 7 in dimension 6 and the excess 11 in dimension 7. Missing: that they come from the second construction. `ProductsMissExcess.second_construction_supplies_missing` has this.
A separate reader read the Lean statements and their definitions alone, without the proofs, and then compared them with the printed text.
`second_construction_supplies_missing` has both halves of the sentence and names the second construction. A separate reader found it the same as that sentence.
`prime_ne_mul` is a step; it states no printed sentence.
-/

namespace CountingPolytopes.ProductsMissExcess

open CountingPolytopes CountingPolytopes.SimplexExcess

/-- A prime `p` is not a product `a b` with `a + b ≤ p`.

Hand proof. If `a b = p`, then `a` divides the prime `p`, so `a = 1` or `a = p`. Then `b = p` or `b = 1`,
and in both cases `a + b = p + 1`.

Fidelity. A step for the theorems below; the print does not state it. -/
theorem prime_ne_mul {p a b : ℕ} (hp : p.Prime) (h : a + b ≤ p) : a * b ≠ p := by
  intro e
  rcases (Nat.dvd_prime hp).1 ⟨b, e.symm⟩ with ha | ha
  · subst ha
    rw [one_mul] at e
    omega
  · subst ha
    have hb : b = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [e, mul_one])
    omega

/-- In dimension at most 7, no product of two simplices, and no pyramid over such a product (iterated
`k` times), has the excess 7 or 11. Here `product a b` is the family of vertex vectors of the product,
so its index type counts the vertices; a `k`-fold pyramid has `k` more vertices and dimension.

Printed words: "In small dimensions the products do not give every small excess".

Hand proof. The product of the simplices of dimensions `a` and `b` has `(a + 1)(b + 1)` vertices and
dimension `a + b`, so its excess is `a b`. A `k`-fold pyramid over it has `(a + 1)(b + 1) + k` vertices
and dimension `a + b + k`, so the excess is again `a b`. The numbers 7 and 11 are primes. A prime `p`
is `a b` only if one factor is 1 and the other is `p`, so `a + b = p + 1`, which is at least 8.

Fidelity. The print does not name the dimensions or the excesses; "small dimensions" is read as at
most 7 and the missing excesses as 7 and 11. The pyramids (`k > 0`) are added; `k = 0` is the printed
case. The values `a = 0` or `b = 0` (a simplex) are allowed. The pyramid is counted by its numbers of
vertices and dimensions only; it is not constructed here. -/
theorem products_miss_seven_eleven (a b k : ℕ) (hd : a + b + k ≤ 7) (e : ℕ) (he : e = 7 ∨ e = 11) :
    Fintype.card (Option (Fin a) × Option (Fin b)) + k ≠ (a + b + k) + 1 + e := by
  intro h
  have hp : e.Prime := by rcases he with rfl | rfl <;> norm_num
  have h7 : 7 ≤ e := by omega
  have hc : Fintype.card (Option (Fin a) × Option (Fin b)) = a * b + a + b + 1 := by
    simp; ring
  rw [hc] at h
  exact prime_ne_mul (a := a) (b := b) hp (by omega) (by omega)

/-- Of the excesses 1 to 12, the products of two simplices of dimension `a + b ≤ 7` give exactly those
other than 7 and 11.

Printed words: "In small dimensions the products do not give every small excess, and a second
construction supplies the missing ones." and "For the products we take
$(a,b)=(1,1),(1,2),(1,3),(2,2),(2,3),(2,4),(3,3),(2,5),(3,4)$".

Hand proof. 7 and 11 are primes greater than 6, so they are not `a b` with `a + b ≤ 7`
(`prime_ne_mul`). The other ten numbers are 1·1, 1·2, 1·3, 2·2, 1·5, 2·3, 2·4, 3·3, 2·5 and 3·4, and
in each case `a + b ≤ 7`.

Fidelity. The excess of the product is written as the number `a b`; that this is the excess of the
product polytope is `SimplexExcess.product_hpoly_hpu` with the vertex count used in
`products_miss_seven_eleven`. The excess 5 is here the product 1·5, in dimension 6. -/
theorem product_excesses_to_twelve (e : ℕ) (h1 : 1 ≤ e) (h2 : e ≤ 12) :
    (∃ a b : ℕ, a + b ≤ 7 ∧ a * b = e) ↔ e ≠ 7 ∧ e ≠ 11 := by
  constructor
  · rintro ⟨a, b, hd, h⟩
    constructor
    · rintro rfl
      exact prime_ne_mul (a := a) (b := b) (p := 7) (by norm_num) hd h
    · rintro rfl
      exact prime_ne_mul (a := a) (b := b) (p := 11) (by norm_num) (by omega) h
  · rintro ⟨h7, h11⟩
    have w : ∀ a b : ℕ, a + b ≤ 7 → a * b = e → ∃ a b : ℕ, a + b ≤ 7 ∧ a * b = e :=
      fun a b h h' => ⟨a, b, h, h'⟩
    have : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w 1 1 (by norm_num) (by norm_num)
    · exact w 1 2 (by norm_num) (by norm_num)
    · exact w 1 3 (by norm_num) (by norm_num)
    · exact w 2 2 (by norm_num) (by norm_num)
    · exact w 1 5 (by norm_num) (by norm_num)
    · exact w 2 3 (by norm_num) (by norm_num)
    · exact w 2 4 (by norm_num) (by norm_num)
    · exact w 3 3 (by norm_num) (by norm_num)
    · exact w 2 5 (by norm_num) (by norm_num)
    · exact w 3 4 (by norm_num) (by norm_num)

/-- The second construction supplies the two missing excesses in dimensions at most 7: the excess 7 in
dimension 6 and the excess 11 in dimension 7.

Printed words: "and a second construction supplies the missing ones."

Hand proof. The second construction with `(a, b)` gives a projectively unique polytope of dimension
`a + b` and excess `a b - 1`. Take `(2, 4)` and `(3, 4)`.

Fidelity. `HasExcess d e` says that a projectively unique `d`-polytope with `d + 1 + e` vertices exists;
it does not name the construction. The next theorem names it. -/
theorem second_supplies_missing : HasExcess 6 7 ∧ HasExcess 7 11 :=
  ⟨(second_excess (a := 2) (b := 4) (by norm_num) (by norm_num)).2,
    (second_excess (a := 3) (b := 4) (by norm_num) (by norm_num)).2⟩

/-- Among the excesses 1 to 12 there is one that no product of two simplices of dimension at most 7 has, and
the second construction supplies each such excess in a dimension at most 7. Here `product a b` is the family
of vertex vectors of the product, so its index type counts the vertices, and `vsum a b` is the family of the
vertices of the vertex sum of the duals of the two prisms.

Printed words: "In small dimensions the products do not give every small excess, and a second construction
supplies the missing ones." and "The dual of this vertex sum is a projectively unique polytope with
$a+b+ab$ vertices and dimension $a+b$ [McMullen, Section 6], so its excess is $ab-1$."

Hand proof. The product of the simplices of dimensions `a` and `b` has `(a + 1)(b + 1) = (a + b) + 1 + a b`
vertices, so its excess is `a b`. For `a + b ≤ 7` this is not 7 (`products_miss_seven_eleven`), which gives the
first part. The excesses from 1 to 12 that no such product has are 7 and 11 (`product_excesses_to_twelve`).
The second construction has `a + b + a b = (a + b) + 1 + (a b - 1)` vertices. With `(a, b) = (2, 4)` it has the
dimension 6 and the excess 7, and with `(3, 4)` the dimension 7 and the excess 11.

Fidelity. The print does not name the dimensions or the excesses. "Small dimensions" is read as at most 7 and
"small excess" as 1 to 12, the numbers of the next paragraphs of the print. The second polytope is named by its
vertex vectors `second a b`, and the statement says that it is the dual of `vsum a b`. That `vsum a b` is the
vertex sum of the duals of the prisms, at the vertices that belong to a base of each prism, is a part of
`SecondConstruction.second_construction` and is not repeated here. The print also uses the second construction
with `(2, 3)` for the excess 5; the product with `(1, 5)` has this excess in dimension 6, so 5 is not missing
here. No published theorem is assumed. -/
theorem second_construction_supplies_missing :
    (∃ e, 1 ≤ e ∧ e ≤ 12 ∧ ∀ a b : ℕ, a + b ≤ 7 →
      Fintype.card (Option (Fin a) × Option (Fin b)) ≠ (a + b) + 1 + e) ∧
    ∀ e, 1 ≤ e → e ≤ 12 →
      (∀ a b : ℕ, a + b ≤ 7 → Fintype.card (Option (Fin a) × Option (Fin b)) ≠ (a + b) + 1 + e) →
      ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b ≤ 7 ∧
        (∀ p : Sp a b, (∀ f, 0 ≤ SecondConstruction.vsum a b f p) ↔
          p ∈ SecondConstruction.Cone (second a b)) ∧
        PU6.HPoly (second a b) ∧ PU6.HPU (second a b) ∧ Module.finrank ℝ (Sp a b) = (a + b) + 1 ∧
        Fintype.card ((Fin a ⊕ Fin b) ⊕ (Fin a × Fin b)) = (a + b) + 1 + e := by
  refine ⟨⟨7, by norm_num, by norm_num, fun a b h => ?_⟩, fun e h1 h2 h => ?_⟩
  · exact products_miss_seven_eleven a b 0 h 7 (Or.inl rfl)
  · have key : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b ≤ 7 → a + b + a * b = (a + b) + 1 + e →
        ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b ≤ 7 ∧
          (∀ p : Sp a b, (∀ f, 0 ≤ SecondConstruction.vsum a b f p) ↔
            p ∈ SecondConstruction.Cone (second a b)) ∧
          PU6.HPoly (second a b) ∧ PU6.HPU (second a b) ∧ Module.finrank ℝ (Sp a b) = (a + b) + 1 ∧
          Fintype.card ((Fin a ⊕ Fin b) ⊕ (Fin a × Fin b)) = (a + b) + 1 + e := by
      intro a b ha hb hd hc
      obtain ⟨-, -, s1, s2, s3, s4, s5, -⟩ := SecondConstruction.second_construction ha hb
      exact ⟨a, b, ha, hb, hd, s1, s2, s3, s4, s5.trans hc⟩
    have h' : ¬ ∃ a b : ℕ, a + b ≤ 7 ∧ a * b = e := by
      rintro ⟨a, b, hd, hab⟩
      refine h a b hd ?_
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      rw [← hab]; ring
    have h'' : e = 7 ∨ e = 11 := by
      by_contra hn
      exact h' ((product_excesses_to_twelve e h1 h2).2 (by omega))
    rcases h'' with rfl | rfl
    · exact key 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact key 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For every bound `D ≥ 1` on the dimension there is an excess `e` with `D < e ≤ 2 D` that no product of
two simplices of dimension at most `D` has.

Printed words: "In small dimensions the products do not give every small excess".

Hand proof. By Bertrand's postulate there is a prime `p` with `D < p ≤ 2 D`. If `a + b ≤ D`, then
`a + b ≤ p`, so `a b ≠ p` (`prime_ne_mul`).

Fidelity. A form for every dimension bound; the print says only "small dimensions".
For `D ≤ 7` the number `2 D` is larger than each product `a b` with `a + b ≤ D`, so for these `D` the theorem alone
shows no gap between the excesses of the products; `product_excesses_to_twelve` does. -/
theorem products_miss_an_excess (D : ℕ) (hD : 1 ≤ D) :
    ∃ e, D < e ∧ e ≤ 2 * D ∧ ∀ a b : ℕ, a + b ≤ D → a * b ≠ e := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
  exact ⟨p, h1, h2, fun a b h => prime_ne_mul hp (by omega)⟩

end CountingPolytopes.ProductsMissExcess

#print axioms CountingPolytopes.ProductsMissExcess.prime_ne_mul
#print axioms CountingPolytopes.ProductsMissExcess.products_miss_seven_eleven
#print axioms CountingPolytopes.ProductsMissExcess.product_excesses_to_twelve
#print axioms CountingPolytopes.ProductsMissExcess.second_supplies_missing
#print axioms CountingPolytopes.ProductsMissExcess.second_construction_supplies_missing
#print axioms CountingPolytopes.ProductsMissExcess.products_miss_an_excess
