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
# Hand proof and fidelity statement

"Projective uniqueness and the number of convex polytopes", Appendix B, Table B.1 (the order of the 36 objects), used in Lemma 9.3.

=== HAND PROOF
The vertex v has the number v, and the row F_j has the number 50 + j. Table B.1 is one concrete list of 36 lines. A line has a new object t, a list of triples of known objects, and four conditions g_1/d_1, ..., g_4/d_4.

1. The check of a line (`lineOk`), for a list K of known objects: t is not in K. Each g_i is incident with t. The four conditions form a triangular pattern: g_i is off d_i, and g_j is on d_i for j > i. Each triple consists of objects of K, it has a triangular pattern, and it lies on two of the four objects g_i, one of which is off a d that the other one is on. Each g_i is in K or a triple lies on it. At most two of the g_i are not in K. The kernel of the proof assistant evaluates the check for the 36 lines in the printed order, with K = {1, 7, 14, 3, 0, 15, F7, F10, 16, F5} at the start (`table_checked`).

2. The meaning of a line (`line_sound`). Let two realizations be given in which the vectors and forms of the objects of K are equal up to factors that are not 0. Let X_a and X'_a be the vectors of the object a. We show that X_(g_i) . X'_t = 0 for each i. If g_i is in K, this holds because X'_(g_i) is a multiple of X_(g_i). If not, a triple s_1, s_2, s_3 lies on g_i, and on two objects p, q of the four. X'_p and X'_q are independent, X'_(s_1), X'_(s_2), X'_(s_3) are independent, and both spaces are orthogonal to each other; X'_t is orthogonal to X'_p and X'_q. By dimension, X'_t is a combination of X'_(s_1), X'_(s_2), X'_(s_3). These are multiples of X_(s_1), X_(s_2), X_(s_3), which are orthogonal to X_(g_i). So X_(g_i) . X'_t = 0. The four vectors X_(g_i) are independent by the pattern, X_t is orthogonal to them, and X_t and X'_t are not 0. So X'_t is a multiple of X_t.

3. `table_B1`. Induction on the lines. At the end K contains all 46 objects.

=== STATEMENTS
Printed (proof of Lemma 9.3): "Table B.1 in Appendix B gives an order of the 36 remaining objects. In each line the new object satisfies four independent linear conditions; the triangular pattern in the last column shows the independence. Two of these conditions can come from objects that are not yet known. Then the third column gives three known objects. By Section 7 the new object is in their span, and the other two conditions are known. So the new object is determined up to a factor."
Printed (Appendix B): "In the third column there are three known objects whose span contains the new object, with a triangular pattern. The last column gives four independent conditions for the new object, with a triangular pattern. If the third column is not empty, then two of these four conditions are incidences that the new object has in common with the three objects. In lines 26 and 34 the new object is in the intersection of two spans, and each span gives two of the conditions."
* steps : the 36 lines of Table B.1, with the same text as in the source of the paper.
* table_checked : each line has the printed properties, for the objects that are known at that line; the 10 objects of Lemma 9.2 and the 36 new objects are all 46 objects, without repetition.
* two_spans : lines 26 and 34 are the two lines with two triples.
* table_B1 : if two realizations of T_21 agree up to factors different from 0 at the vertices 1, 7, 14, 3, 0, 15, 16 and at the rows F7, F10, F5, then they agree up to such factors at all 21 vertices and all 25 rows. The proof goes through the lines in the printed order.
Remark: the paper says that two of the conditions can come from objects that are not yet known. The check has "at most two". In some lines with a third column (for example line 20) all four conditions are known, and in others (for example line 6) one of them is not known; a check with "exactly two for each triple" fails.
Difference: the printed Lemma 9.3 says this with the six numbers x, q, a, u, k, C in place of the ten objects; by Lemma 9.2 the ten objects are determined by these numbers. The formulas of the lemma are not part of this module.
Reader verdicts:
- `CountingPolytopes.StepOrder.table_checked`: SAME, Appendix B, Table B.1, the 36 lines: All 36 printed lines in the printed order; patterns, spans of three known objects and the four incidences are tested.
- `CountingPolytopes.StepOrder.table_B1`: SAME, Appendix B, Table B.1, conclusion: The ten start objects determine all 21 vectors and 25 forms up to nonzero factors; the six numbers x,q,a,u,k,C are exactly the coordinates of these ten.
- `CountingPolytopes.StepOrder.two_spans`: SAME, Appendix B, Table B.1, lines with two spans: Exactly lines 26 and 34 have two spans.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

open Module Short.Table Short.Six PT4 PT4.T21

namespace CountingPolytopes.StepOrder

/-- `a` is on `b`: one of them is a vertex `v < 21`, the other one is a row, with the number `50 + j`. -/
def onn (a b : ℕ) : Bool := (decide (a < 21) && decide (50 ≤ b) && decide (b < 75) && (rows.getD (b - 50) []).contains a) ||
  (decide (b < 21) && decide (50 ≤ a) && decide (a < 75) && (rows.getD (a - 50) []).contains b)
/-- `a` is off `b`. -/
def offn (a b : ℕ) : Bool := (decide (a < 21) && decide (50 ≤ b) && decide (b < 75) && !(rows.getD (b - 50) []).contains a) ||
  (decide (b < 21) && decide (50 ≤ a) && decide (a < 75) && !(rows.getD (a - 50) []).contains b)

/-- A line: the new object, the triples (third column), and the four conditions (last column). The pair `(a, b)` is the printed `a/b`. -/
abbrev Line := ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ)

/-- Table B.1. -/
def steps : List Line := [
  (50, [], [(0, 53), (3, 60), (1, 64), (7, 51)]),
  (53, [], [(3, 61), (1, 64), (7, 54), (15, 50)]),
  (54, [], [(0, 57), (14, 53), (3, 61), (15, 50)]),
  (62, [], [(1, 65), (7, 54), (14, 63), (16, 50)]),
  (13, [], [(60, 3), (54, 10), (55, 14), (57, 0)]),
  (8, [[(0, 56), (14, 55), (13, 50)]], [(52, 3), (54, 1), (50, 5), (53, 0)]),
  (10, [[(1, 64), (7, 54), (15, 50)]], [(61, 3), (53, 13), (55, 14), (57, 0)]),
  (17, [[(16, 53), (15, 51), (10, 50)]], [(57, 11), (55, 16), (63, 1), (62, 0)]),
  (56, [], [(1, 57), (14, 55), (13, 62), (17, 50)]),
  (63, [[(55, 1), (62, 13), (56, 0)]], [(11, 57), (17, 54), (15, 62), (16, 50)]),
  (11, [[(0, 53), (3, 58), (10, 50)]], [(51, 17), (55, 1), (62, 13), (56, 0)]),
  (61, [], [(15, 62), (7, 56), (1, 51), (11, 50)]),
  (19, [[(7, 54), (14, 63), (16, 50)]], [(65, 11), (62, 10), (61, 16), (63, 0)]),
  (74, [], [(8, 63), (15, 62), (16, 61), (19, 50)]),
  (64, [], [(7, 74), (8, 61), (15, 62), (19, 50)]),
  (52, [[(50, 15), (74, 4), (64, 0)]], [(6, 54), (0, 70), (8, 56), (14, 50)]),
  (70, [[(74, 0), (50, 2), (52, 1)]], [(6, 54), (8, 57), (14, 63), (16, 50)]),
  (9, [[(0, 53), (3, 58), (10, 50)]], [(51, 13), (55, 14), (60, 0), (52, 1)]),
  (18, [[(1, 52), (13, 51), (9, 50)]], [(64, 12), (74, 1), (59, 7), (60, 0)]),
  (59, [[(60, 0), (55, 2), (52, 1)]], [(9, 56), (13, 61), (1, 51), (11, 50)]),
  (66, [[(53, 11), (61, 4), (59, 0)]], [(5, 50), (1, 51), (0, 53), (3, 52)]),
  (12, [[(1, 52), (13, 51), (9, 50)]], [(74, 9), (59, 14), (60, 2), (70, 0)]),
  (51, [[(53, 13), (55, 14), (57, 0)]], [(12, 55), (10, 50), (3, 52), (0, 53)]),
  (65, [[(54, 17), (57, 1), (62, 0)]], [(16, 60), (14, 64), (7, 58), (18, 50)]),
  (73, [[(55, 15), (61, 16), (63, 0)]], [(10, 59), (11, 60), (18, 51), (12, 50)]),
  (58, [[(64, 1), (60, 5), (59, 0)], [(55, 15), (61, 16), (63, 0)]], [(4, 73), (18, 51), (10, 56), (11, 50)]),
  (5, [[(1, 64), (7, 54), (15, 50)]], [(58, 1), (61, 3), (53, 0), (66, 6)]),
  (4, [[(1, 52), (13, 51), (9, 50)]], [(64, 1), (60, 5), (59, 0), (66, 6)]),
  (20, [], [(74, 2), (66, 12), (70, 10), (73, 0)]),
  (2, [[(8, 60), (14, 51), (9, 50)]], [(70, 0), (52, 3), (51, 1), (66, 6)]),
  (68, [], [(7, 66), (1, 69), (4, 67), (20, 50)]),
  (6, [[(8, 60), (14, 51), (9, 50)]], [(68, 8), (70, 0), (52, 1), (50, 2)]),
  (67, [[(52, 3), (51, 1), (66, 6)]], [(2, 50), (0, 68), (1, 52), (6, 51)]),
  (71, [[(68, 8), (74, 2), (70, 0)], [(58, 7), (60, 6), (64, 0)]], [(6, 72), (20, 58), (4, 65), (18, 50)]),
  (69, [[(66, 12), (70, 10), (73, 0)]], [(20, 51), (2, 53), (3, 58), (10, 50)]),
  (72, [[(58, 7), (60, 6), (64, 0)]], [(4, 73), (18, 69), (10, 66), (20, 50)])]

/-- A triangular pattern: in each pair the first object is off the second one, and the first objects of all later pairs are on it. -/
def tri : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: l => offn p.1 p.2 && (l.all fun q => onn q.1 p.2) && tri l

/-- The triple `s` lies on two of the conditions `co`, which are independent. -/
def common (co s : List (ℕ × ℕ)) : Bool := co.any fun p => co.any fun q => offn p.1 p.2 && onn q.1 p.2 && s.all fun a => onn a.1 p.1 && onn a.1 q.1

/-- The check of a line for the list `K` of known objects. -/
def lineOk (K : List ℕ) (l : Line) : Bool :=
  !K.contains l.1 && decide (l.2.2.length = 4) && tri l.2.2 && (l.2.2.all fun p => onn p.1 l.1) &&
  (l.2.1.all fun s => decide (s.length = 3) && tri s && (s.all fun a => K.contains a.1) && common l.2.2 s) &&
  (l.2.2.all fun p => K.contains p.1 || l.2.1.any fun s => s.all fun a => onn a.1 p.1) &&
  decide ((l.2.2.filter fun p => !K.contains p.1).length ≤ 2)

/-- The check of a list of lines. -/
def linesOk : List ℕ → List Line → Bool
  | _, [] => true
  | K, l :: L => lineOk K l && linesOk (l.1 :: K) L

/-- The objects of Lemma 9.2: the vertices 1, 7, 14, 3, 0, 15, the rows `F₇`, `F₁₀`, the vertex 16 and the row `F₅`. -/
def start : List ℕ := [1, 7, 14, 3, 0, 15, 57, 60, 16, 55]

/-- All 36 lines have the printed properties, and the ten first objects and the 36 new objects are the 46 objects, each one once. -/
theorem table_checked : linesOk start steps = true ∧ steps.length = 36 ∧ (start ++ steps.map Prod.fst).Nodup ∧
    ∀ a, a ∈ start ++ steps.map Prod.fst ↔ a ∈ List.range 21 ++ (List.range 25).map (50 + ·) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun a => ?_⟩
  have h1 : (start ++ steps.map Prod.fst).all (fun a => (List.range 21 ++ (List.range 25).map (50 + ·)).contains a) = true := by decide +kernel
  have h2 : (List.range 21 ++ (List.range 25).map (50 + ·)).all (fun a => (start ++ steps.map Prod.fst).contains a) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.1 (List.all_eq_true.1 h1 a h), fun h => List.contains_iff_mem.1 (List.all_eq_true.1 h2 a h)⟩

/-- The lines with two triples are the lines 26 and 34. -/
theorem two_spans : ((List.range 36).filter fun i => decide ((steps.getD i (0, [], [])).2.1.length = 2)).map (· + 1) = [26, 34] := by decide +kernel

/-- the zeros and signs of a realization, for all 25 rows -/
structure Gm (X : ℕ → E5) : Prop where
  z : ∀ a b, onn a b = true → X a ⬝ᵥ X b = 0
  p : ∀ a b, offn a b = true → 0 < X a ⬝ᵥ X b

theorem li_two {X : ℕ → E5} (G : Gm X) {a b d : ℕ} (h1 : offn a d = true) (h2 : onn b d = true) (h3 : X b ≠ 0) : LinearIndependent ℝ ![X a, X b] := by
  refine Z.li2 (p := X d) ?_ ?_ h3
  · rw [dotProduct_comm]; exact (G.p _ _ h1).ne'
  · rw [dotProduct_comm]; exact G.z _ _ h2

theorem line_sound {X X' : ℕ → E5} (G : Gm X) (G' : Gm X') {K : List ℕ} (hK : ∀ a ∈ K, ∃ s : ℝ, s ≠ 0 ∧ X' a = s • X a) (n0 : ∀ a, (a < 21 ∨ 50 ≤ a ∧ a < 75) → X a ≠ 0 ∧ X' a ≠ 0)
    {l : Line} (e : lineOk K l = true) : ∃ s : ℝ, s ≠ 0 ∧ X' l.1 = s • X l.1 := by
  have rng : ∀ {a b}, onn a b = true → (a < 21 ∨ 50 ≤ a ∧ a < 75) ∧ (b < 21 ∨ 50 ≤ b ∧ b < 75) := by
    intro a b h
    simp only [onn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  obtain ⟨t, S, co⟩ := l
  simp only [lineOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at e
  obtain ⟨⟨⟨⟨⟨⟨_, h4⟩, ht⟩, hon⟩, hS⟩, hco⟩, _⟩ := e
  -- each condition holds for the new vector of the second realization
  have key : ∀ p ∈ co, X p.1 ⬝ᵥ X' t = 0 := by
    intro p hp
    rcases hco p hp with h | ⟨s, hs, hsp⟩
    · obtain ⟨c, hc, ec⟩ := hK _ h
      have := G'.z _ _ (hon p hp)
      rw [ec, smul_dotProduct, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hc
    · obtain ⟨⟨⟨s3, st⟩, sK⟩, sc⟩ := hS s hs
      match s, s3 with
      | [a, b, c], _ =>
        simp only [common, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at sc
        obtain ⟨u, hu, w, hw, ⟨o1, o2⟩, o3⟩ := sc
        simp only [tri, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at st
        obtain ⟨⟨t1, t2, t3⟩, ⟨t4, t5⟩, ⟨t6, _⟩, _⟩ := st
        have q : ∀ {a b}, X' a ⬝ᵥ X' b = X' b ⬝ᵥ X' a := fun {a b} => dotProduct_comm _ _
        have la := o3 a (by simp); have lb := o3 b (by simp); have lc := o3 c (by simp)
        have l3 : LinearIndependent ℝ ![X' a.1, X' b.1, X' c.1] := by
          refine Z.li3 (p := X' a.2) (q := X' b.2) ?_ ?_ ?_ ?_ ?_ (n0 _ (rng lc.1).1).2
          · rw [q]; exact (G'.p _ _ t1).ne'
          · rw [q]; exact G'.z _ _ t2
          · rw [q]; exact G'.z _ _ t3
          · rw [q]; exact (G'.p _ _ t4).ne'
          · rw [q]; exact G'.z _ _ t5
        have l2 := li_two G' o1 o2 (n0 _ (rng la.2).2).2
        have zz : ∀ {a b}, onn a b = true → X' b ⬝ᵥ X' a = 0 := fun h => by rw [dotProduct_comm]; exact G'.z _ _ h
        obtain ⟨i, j, k, ex⟩ := Z.in_plane l3 l2 (zz la.1) (zz lb.1) (zz lc.1) (G'.z _ _ (hon u hu)) (zz la.2) (zz lb.2) (zz lc.2) (G'.z _ _ (hon w hw))
        have zx : ∀ r ∈ [a, b, c], X p.1 ⬝ᵥ X' r.1 = 0 := fun r hr => by
          obtain ⟨m, _, em⟩ := hK _ (sK r hr)
          rw [em, dotProduct_smul, dotProduct_comm, G.z _ _ (hsp r hr), smul_zero]
        rw [ex]
        exact Z.dot3 i j k (zx a (by simp)) (zx b (by simp)) (zx c (by simp))
  match co, h4 with
  | [a, b, c, d], _ =>
    simp only [tri, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ht
    obtain ⟨⟨t1, t2, t3, t4⟩, ⟨t5, t6, t7⟩, ⟨t8, t9⟩, ⟨t10, _⟩, _⟩ := ht
    have q : ∀ {a b}, X a ⬝ᵥ X b = X b ⬝ᵥ X a := fun {a b} => dotProduct_comm _ _
    have od := hon d (by simp)
    have l4 : LinearIndependent ℝ ![X a.1, X b.1, X c.1, X d.1] := by
      refine Z.li4 (p := X a.2) (q := X b.2) (r := X c.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n0 _ (rng od).1).1
      · rw [q]; exact (G.p _ _ t1).ne'
      · rw [q]; exact G.z _ _ t2
      · rw [q]; exact G.z _ _ t3
      · rw [q]; exact G.z _ _ t4
      · rw [q]; exact (G.p _ _ t5).ne'
      · rw [q]; exact G.z _ _ t6
      · rw [q]; exact G.z _ _ t7
      · rw [q]; exact (G.p _ _ t8).ne'
      · rw [q]; exact G.z _ _ t9
    exact Z.meet_planes l4 (G.z _ _ (hon a (by simp))) (G.z _ _ (hon b (by simp))) (G.z _ _ (hon c (by simp))) (G.z _ _ od)
      (key a (by simp)) (key b (by simp)) (key c (by simp)) (key d (by simp)) (n0 _ (rng od).2).1 (n0 _ (rng od).2).2

theorem lines_sound {X X' : ℕ → E5} (G : Gm X) (G' : Gm X') (n0 : ∀ a, (a < 21 ∨ 50 ≤ a ∧ a < 75) → X a ≠ 0 ∧ X' a ≠ 0) (L : List Line) :
    ∀ K : List ℕ, (∀ a ∈ K, ∃ s : ℝ, s ≠ 0 ∧ X' a = s • X a) → linesOk K L = true → ∀ a ∈ K ++ L.map Prod.fst, ∃ s : ℝ, s ≠ 0 ∧ X' a = s • X a := by
  induction L with
  | nil => intro K hK _ a ha; exact hK a (by simpa using ha)
  | cons l L ih =>
    intro K hK e a ha
    simp only [linesOk, Bool.and_eq_true] at e
    have h1 := line_sound G G' hK n0 e.1
    refine ih (l.1 :: K) (fun b hb => ?_) e.2 a ?_
    · rcases List.mem_cons.1 hb with rfl | hb
      exacts [h1, hK b hb]
    · simp only [List.map_cons, List.mem_append, List.mem_cons] at ha ⊢
      tauto

theorem gm {x : Fin 21 → E5} {h : Fin 25 → Dual ℝ E5} (R : Realization T21 4 x h) : Gm (all x h) := by
  have dot : ∀ (v : Fin 21) (f : Fin 25), all x h v ⬝ᵥ all x h (50 + f) = h f (x v) := fun v f => by rw [dotProduct_comm, all_v, all_f, vec_dot]
  constructor
  · intro a b e
    simp only [onn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at e
    rcases e with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · obtain ⟨f, rfl⟩ : ∃ f, b = 50 + f := ⟨b - 50, by omega⟩
      rw [Nat.add_sub_cancel_left] at h4
      exact (dot ⟨a, h1⟩ ⟨f, by omega⟩).trans (R.zero _ _ h4)
    · obtain ⟨f, rfl⟩ : ∃ f, a = 50 + f := ⟨a - 50, by omega⟩
      rw [Nat.add_sub_cancel_left] at h4
      rw [dotProduct_comm]
      exact (dot ⟨b, h1⟩ ⟨f, by omega⟩).trans (R.zero _ _ h4)
  · intro a b e
    simp only [offn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
    rcases e with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · obtain ⟨f, rfl⟩ : ∃ f, b = 50 + f := ⟨b - 50, by omega⟩
      rw [Nat.add_sub_cancel_left] at h4
      refine lt_of_lt_of_eq (R.pos ⟨f, by omega⟩ ⟨a, h1⟩ fun h => ?_) (dot ⟨a, h1⟩ ⟨f, by omega⟩).symm
      rw [List.contains_iff_mem.2 (show a ∈ rows.getD f [] from h)] at h4; exact absurd h4 (by decide)
    · obtain ⟨f, rfl⟩ : ∃ f, a = 50 + f := ⟨a - 50, by omega⟩
      rw [Nat.add_sub_cancel_left] at h4
      rw [dotProduct_comm]
      refine lt_of_lt_of_eq (R.pos ⟨f, by omega⟩ ⟨b, h1⟩ fun h => ?_) (dot ⟨b, h1⟩ ⟨f, by omega⟩).symm
      rw [List.contains_iff_mem.2 (show b ∈ rows.getD f [] from h)] at h4; exact absurd h4 (by decide)

theorem has_off : ((List.range 21 ++ (List.range 25).map (50 + ·)).all fun a => (List.range 75).any fun b => offn a b) = true := by decide +kernel

theorem nonzero {X : ℕ → E5} (G : Gm X) (a : ℕ) (ha : a < 21 ∨ 50 ≤ a ∧ a < 75) : X a ≠ 0 := by
  have hm : a ∈ List.range 21 ++ (List.range 25).map (50 + ·) := by
    simp only [List.mem_append, List.mem_range, List.mem_map]
    rcases ha with h | h
    exacts [.inl h, .inr ⟨a - 50, by omega, by omega⟩]
  obtain ⟨b, _, hb⟩ := List.any_eq_true.1 (List.all_eq_true.1 has_off a hm)
  exact Z.ne_of_dot' (G.p _ _ hb)

/-- **Table B.1.** Two realizations that agree up to factors at the ten objects of Lemma 9.2 agree up to factors at all 46 objects. -/
theorem table_B1 {x x' : Fin 21 → E5} {h h' : Fin 25 → Dual ℝ E5} (R : Realization T21 4 x h) (R' : Realization T21 4 x' h')
    (hv : ∀ v ∈ ([1, 7, 14, 3, 0, 15, 16] : List (Fin 21)), ∃ s : ℝ, s ≠ 0 ∧ x' v = s • x v) (hf : ∀ f ∈ ([7, 10, 5] : List (Fin 25)), ∃ s : ℝ, s ≠ 0 ∧ h' f = s • h f) :
    (∀ v, ∃ s : ℝ, s ≠ 0 ∧ x' v = s • x v) ∧ ∀ f, ∃ s : ℝ, s ≠ 0 ∧ h' f = s • h f := by
  have G := gm R
  have G' := gm R'
  have kv : ∀ v : Fin 21, (∃ s : ℝ, s ≠ 0 ∧ x' v = s • x v) ↔ ∃ s : ℝ, s ≠ 0 ∧ all x' h' v = s • all x h v := fun v => by rw [all_v, all_v]
  have kf : ∀ f : Fin 25, (∃ s : ℝ, s ≠ 0 ∧ h' f = s • h f) ↔ ∃ s : ℝ, s ≠ 0 ∧ all x' h' (50 + f) = s • all x h (50 + f) := fun f => by
    rw [all_f, all_f]
    refine exists_congr fun s => and_congr_right fun _ => ⟨fun e => ?_, fun e => LinearMap.ext fun y => ?_⟩
    · rw [e]; rfl
    · rw [← vec_dot, e, smul_dotProduct, vec_dot]; rfl
  have hK : ∀ a ∈ start, ∃ s : ℝ, s ≠ 0 ∧ all x' h' a = s • all x h a := by
    intro a ha
    simp only [start, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(kv 1).1 (hv 1 (by simp)), (kv 7).1 (hv 7 (by simp)), (kv 14).1 (hv 14 (by simp)), (kv 3).1 (hv 3 (by simp)), (kv 0).1 (hv 0 (by simp)), (kv 15).1 (hv 15 (by simp)),
      (kf 7).1 (hf 7 (by simp)), (kf 10).1 (hf 10 (by simp)), (kv 16).1 (hv 16 (by simp)), (kf 5).1 (hf 5 (by simp))]
  have main := lines_sound G G' (fun a ha => ⟨nonzero G a ha, nonzero G' a ha⟩) steps start hK table_checked.1
  refine ⟨fun v => (kv v).2 (main _ ((table_checked.2.2.2 _).2 ?_)), fun f => (kf f).2 (main _ ((table_checked.2.2.2 _).2 ?_))⟩
  · exact List.mem_append_left _ (List.mem_range.2 v.2)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨f, List.mem_range.2 f.2, rfl⟩)

end CountingPolytopes.StepOrder
