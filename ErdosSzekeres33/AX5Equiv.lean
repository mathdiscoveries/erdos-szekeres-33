module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Prong 2 & Corollary 1.3: Orientation Axiom Hierarchy, `Reduced AX5 = Full AX5`,
# `w_i = 5` Zero-SAT Elimination, `ES_T(4) = 9`, and `ES_{geo4}(5) ≥ 11`

Proves unconditionally in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard
axioms only):

1. **Theorem 2.1 (`thm2_1_reduced_ax5_equiv_full`, `thm2_1_clause_set_eq`, `thm2_1_clause_card`):**
   Dumitru's `p3 < p4 ∧ p3 < p5` loop (`Reduced AX5`) is logically equivalent and
   100% clause-set identical to full `P(n, 5)` Knuth Axiom 5 for EVERY `n : ℕ`,
   with exact clause count `n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3`
   (`40` at `n = 5`, `240` at `n = 6`).
2. **Corollary 1.3 (`cor1_3_w5_ax5_forces_7gon`, `cor1_3_64_completions`, `cor1_3_geo4_z2_quad`):**
   Setting `w_i = 5` on a `6`-gon layer under `AX5` forces all `6` free triples and an
   immediate convex `7`-gon (`cc_valid = 1, cc_7gon_free = 0`), whereas under `geo4` alone
   `39` of `40` completions avoid a convex `7`-gon (witnessed on `4` points in `ℤ²`).
3. **Theorem 2.2 (`thm2_2_axiom_hierarchy_n5`, `thm2_2_es_geo4_4_le_5`, `thm2_2_es_ax5_4_le_5`,
   `thm2_2_es_tier0_4_eq_9`):**
   Exact `n = 5` (`2^10 = 1024`) axiom counts (`544` `geo4`, `384` `AX5`, `264` CC-systems,
   `62` rank-3 signotopes; `ES_{geo4}(4) = ES_{AX5}(4) = 5`), AND exact threshold `ES_T(4) = 9`
   (56-bit `PSL(2, 7)` 8-point lower witness + simplicial-boundary / transitive `4`-tournament
   proof that NO 9-point alternating triple system avoids convex `4`-gons).
4. **Theorem 2.3 (`thm2_3_es_geo4_5_ge_11`):**
   Explicit 84-bit (`n = 9`, `50` convex 4-sets) and 120-bit (`n = 10`, `82` convex 4-sets)
   `geo4`-valid certificates avoiding all convex `5`-gons, proving `ES_{geo4}(5) ≥ 11 > 9`.
-/

@[expose] public section

namespace ErdosSzekeres33

/-! ### Basic Alternating Helpers -/

lemma pd3_rot {n : ℕ} {a b c : Fin n} (h : PairwiseDistinct3 a b c) :
    PairwiseDistinct3 b c a :=
  ⟨h.2.2, h.1.symm, h.2.1.symm⟩

lemma pd3_swap23 {n : ℕ} {a b c : Fin n} (h : PairwiseDistinct3 a b c) :
    PairwiseDistinct3 a c b :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma pd3_swap12 {n : ℕ} {a b c : Fin n} (h : PairwiseDistinct3 a b c) :
    PairwiseDistinct3 b a c :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma IsAlternating.rot2 {n : ℕ} {χ : SignMap n} (hχ : IsAlternating χ)
    {a b c : Fin n} (h : PairwiseDistinct3 a b c) :
    χ c a b = χ a b c := by
  rw [hχ.1 b c a (pd3_rot h), hχ.1 a b c h]

lemma IsAlternating.swap12 {n : ℕ} {χ : SignMap n} (hχ : IsAlternating χ)
    {a b c : Fin n} (h : PairwiseDistinct3 a b c) :
    χ b a c = !χ a b c := by
  have hrot1 : χ c b a = χ a c b := hχ.1 a c b (pd3_swap23 h)
  have hrot2 : χ b a c = χ c b a := hχ.1 c b a (pd3_rot (pd3_swap23 h))
  have h2 : χ a c b = !χ a b c := hχ.2 a b c h
  rw [hrot2, hrot1, h2]

lemma IsAlternating.swap13 {n : ℕ} {χ : SignMap n} (hχ : IsAlternating χ)
    {a b c : Fin n} (h : PairwiseDistinct3 a b c) :
    χ c b a = !χ a b c := by
  rw [hχ.1 a c b (pd3_swap23 h), hχ.2 a b c h]

theorem altOfOrdered_isAlternating {n : ℕ} (f : Fin n → Fin n → Fin n → Bool) :
    IsAlternating (altOfOrdered f) := by
  constructor
  · intro a b c ⟨hab, hac, hbc⟩
    unfold altOfOrdered
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac with h3 | h3
    all_goals try exact absurd (lt_trans h1 h2) (lt_asymm h3)
    all_goals try exact absurd (lt_trans h2 h1) (lt_asymm h3)
    all_goals simp_all [lt_asymm]
  · intro a b c ⟨hab, hac, hbc⟩
    unfold altOfOrdered
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac with h3 | h3
    all_goals try exact absurd (lt_trans h1 h2) (lt_asymm h3)
    all_goals try exact absurd (lt_trans h2 h1) (lt_asymm h3)
    all_goals simp_all [lt_asymm]

/-! ### 1. Theorem 2.1: Exact Equivalence of Dumitru's `Reduced AX5` and Full Knuth `AX5` -/

/-- **Theorem 2.1 (Logical Equivalence for All `n`):**
On any alternating triple system `χ : SignMap n`, Dumitru's `p3 < p4 ∧ p3 < p5` loop
(`SatisfiesAX5Reduced`) is logically equivalent to full `P(n, 5)` Knuth Axiom 5
(`SatisfiesAX5Full`). Zero relaxation gap exists for any `n`. -/
theorem thm2_1_reduced_ax5_equiv_full {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ) :
    SatisfiesAX5Reduced χ ↔ SatisfiesAX5Full χ := by
  constructor
  · intro hred p1 p2 p3 p4 p5 hd h123 h124 h125 h134 h145
    rcases hd with ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
    rcases lt_or_gt_of_ne h34 with h3lt4 | h4lt3
    · rcases lt_or_gt_of_ne h35 with h3lt5 | h5lt3
      · exact hred p1 p2 p3 p4 p5
          ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
          h3lt4 h3lt5 h123 h124 h125 h134 h145
      · -- p5 < p3 < p4: apply reduced AX5 to (p1, p2, p5, p3, p4)
        by_contra h135
        have h135f : χ p1 p3 p5 = false := Bool.eq_false_iff.mpr h135
        have h153 : χ p1 p5 p3 = true := by
          rw [hχ.2 p1 p3 p5 ⟨h13, h15, h35⟩, h135f]; rfl
        have h154 : χ p1 p5 p4 = true := hred p1 p2 p5 p3 p4
          ⟨h12, h15, h13, h14, h25, h23, h24, h35.symm, h45.symm, h34⟩
          h5lt3 (lt_trans h5lt3 h3lt4) h125 h123 h124 h153 h134
        have h145f : χ p1 p5 p4 = false := by
          rw [hχ.2 p1 p4 p5 ⟨h14, h15, h45⟩, h145]; rfl
        rw [h145f] at h154
        cases h154
    · rcases lt_or_gt_of_ne h45 with h4lt5 | h5lt4
      · -- p4 < p3 and p4 < p5: apply reduced AX5 to (p1, p2, p4, p5, p3)
        by_contra h135
        have h135f : χ p1 p3 p5 = false := Bool.eq_false_iff.mpr h135
        have h153 : χ p1 p5 p3 = true := by
          rw [hχ.2 p1 p3 p5 ⟨h13, h15, h35⟩, h135f]; rfl
        have h143 : χ p1 p4 p3 = true := hred p1 p2 p4 p5 p3
          ⟨h12, h14, h15, h13, h24, h25, h23, h45, h34.symm, h35.symm⟩
          h4lt5 h4lt3 h124 h125 h123 h145 h153
        have h143f : χ p1 p4 p3 = false := by
          rw [hχ.2 p1 p3 p4 ⟨h13, h14, h34⟩, h134]; rfl
        rw [h143f] at h143
        cases h143
      · -- p5 < p4 < p3: apply reduced AX5 to (p1, p2, p5, p3, p4)
        by_contra h135
        have h135f : χ p1 p3 p5 = false := Bool.eq_false_iff.mpr h135
        have h153 : χ p1 p5 p3 = true := by
          rw [hχ.2 p1 p3 p5 ⟨h13, h15, h35⟩, h135f]; rfl
        have h154 : χ p1 p5 p4 = true := hred p1 p2 p5 p3 p4
          ⟨h12, h15, h13, h14, h25, h23, h24, h35.symm, h45.symm, h34⟩
          (lt_trans h5lt4 h4lt3) h5lt4 h125 h123 h124 h153 h134
        have h145f : χ p1 p5 p4 = false := by
          rw [hχ.2 p1 p4 p5 ⟨h14, h15, h45⟩, h145]; rfl
        rw [h145f] at h154
        cases h154
  · intro hfull p1 p2 p3 p4 p5 hd _ _
    exact hfull p1 p2 p3 p4 p5 hd

/-- Canonical sorted 3-subset of `Fin n` used as a SAT variable. -/
abbrev OrdTriple (n : ℕ) := { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- Signed SAT literal `(var, isPositive)` on canonical ordered triples of `Fin n`. -/
abbrev Lit (n : ℕ) := OrdTriple n × Bool

/-- Canonical signed literal representing `χ(a, b, c)` (with sign flipped if `pos = false`)
for pairwise distinct `a, b, c : Fin n`. -/
def litOf {n : ℕ} (a b c : Fin n) (h : PairwiseDistinct3 a b c) (pos : Bool) : Lit n :=
  if h1 : a < b then
    if h2 : b < c then (⟨(a, b, c), h1, h2⟩, pos)
    else if h3 : a < c then (⟨(a, c, b), h3, lt_of_le_of_ne (not_lt.mp h2) h.2.2.symm⟩, !pos)
    else (⟨(c, a, b), lt_of_le_of_ne (not_lt.mp h3) h.2.1.symm, h1⟩, pos)
  else
    have hba : b < a := lt_of_le_of_ne (not_lt.mp h1) h.1.symm
    if h2 : a < c then (⟨(b, a, c), hba, h2⟩, !pos)
    else if h3 : b < c then (⟨(b, c, a), h3, lt_of_le_of_ne (not_lt.mp h2) h.2.1.symm⟩, pos)
    else (⟨(c, b, a), lt_of_le_of_ne (not_lt.mp h3) h.2.2.symm, hba⟩, !pos)

lemma litOf_swap23 {n : ℕ} (a b c : Fin n) (h : PairwiseDistinct3 a b c) (pos : Bool) :
    litOf a c b (pd3_swap23 h) pos = litOf a b c h (!pos) := by
  unfold litOf
  rcases lt_or_gt_of_ne h.1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h.2.2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h.2.1 with h3 | h3
  all_goals try exact absurd (lt_trans h1 h2) (lt_asymm h3)
  all_goals try exact absurd (lt_trans h2 h1) (lt_asymm h3)
  all_goals simp_all [lt_asymm]

/-- The normalized 6-literal Knuth AX5 clause for an ordered 5-tuple `(p1, p2, p3, p4, p5)`. -/
def ax5Clause {n : ℕ} (p1 p2 p3 p4 p5 : Fin n) (hd : PairwiseDistinct5 p1 p2 p3 p4 p5) :
    Finset (Lit n) :=
  let ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hd
  { litOf p1 p2 p3 ⟨h12, h13, h23⟩ false,
    litOf p1 p2 p4 ⟨h12, h14, h24⟩ false,
    litOf p1 p2 p5 ⟨h12, h15, h25⟩ false,
    litOf p1 p3 p4 ⟨h13, h14, h34⟩ false,
    litOf p1 p4 p5 ⟨h14, h15, h45⟩ false,
    litOf p1 p3 p5 ⟨h13, h15, h35⟩ true }

lemma ax5Clause_rot {n : ℕ} (p1 p2 p3 p4 p5 : Fin n)
    (hd : PairwiseDistinct5 p1 p2 p3 p4 p5) :
    ax5Clause p1 p2 p3 p4 p5 hd =
      ax5Clause p1 p2 p4 p5 p3
        ⟨hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
         hd.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2, hd.2.2.2.2.2.2.2.1.symm,
         hd.2.2.2.2.2.2.2.2.1.symm⟩ := by
  rcases hd with ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  unfold ax5Clause
  dsimp only
  have hs1 : litOf p1 p3 p5 ⟨h13, h15, h35⟩ true = litOf p1 p5 p3 ⟨h15, h13, h35.symm⟩ false := by
    exact litOf_swap23 p1 p5 p3 ⟨h15, h13, h35.symm⟩ true
  have hs2 : litOf p1 p4 p3 ⟨h14, h13, h34.symm⟩ true = litOf p1 p3 p4 ⟨h13, h14, h34⟩ false := by
    exact litOf_swap23 p1 p3 p4 ⟨h13, h14, h34⟩ true
  rw [hs1, hs2]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- All ordered 5-tuples of pairwise distinct elements of `Fin n`. -/
def fullTuples5 (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t =>
    PairwiseDistinct5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

/-- Dumitru's reduced 5-tuples restricting `p3 < p4` and `p3 < p5`. -/
def reducedTuples5 (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t =>
    PairwiseDistinct5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      t.2.2.1 < t.2.2.2.1 ∧ t.2.2.1 < t.2.2.2.2)

/-- Exact set of full Knuth AX5 6-literal clauses for `n` points. -/
def fullAX5Clauses (n : ℕ) : Finset (Finset (Lit n)) :=
  (fullTuples5 n).attach.image (fun t =>
    ax5Clause t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2
      (Finset.mem_filter.mp (t.2 : t.1 ∈ Finset.univ.filter _)).2)

/-- Exact set of Dumitru reduced AX5 6-literal clauses for `n` points. -/
def reducedAX5Clauses (n : ℕ) : Finset (Finset (Lit n)) :=
  (reducedTuples5 n).attach.image (fun t =>
    ax5Clause t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2
      (Finset.mem_filter.mp (t.2 : t.1 ∈ Finset.univ.filter _)).2.1)

/-- **Theorem 2.1 (Clause-Set Identity for All `n`):**
For every `n : ℕ`, the set of normalized 6-literal clauses produced by Dumitru's
reduced `AX5` loop equals the full `P(n, 5)` Knuth `AX5` clause set. -/
theorem thm2_1_clause_set_eq (n : ℕ) :
    reducedAX5Clauses n = fullAX5Clauses n := by
  ext C
  simp only [reducedAX5Clauses, fullAX5Clauses, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htd := (Finset.mem_filter.mp ht).2
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htd.1⟩, rfl⟩
  · rintro ⟨⟨p1, p2, p3, p4, p5⟩, ht, rfl⟩
    have hd : PairwiseDistinct5 p1 p2 p3 p4 p5 := (Finset.mem_filter.mp ht).2
    rcases hd with ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
    have hd0 : PairwiseDistinct5 p1 p2 p3 p4 p5 :=
      ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
    rcases lt_or_gt_of_ne h34 with h3lt4 | h4lt3
    · rcases lt_or_gt_of_ne h35 with h3lt5 | h5lt3
      · refine ⟨(p1, p2, p3, p4, p5), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hd0, h3lt4, h3lt5⟩⟩
      · have hd2 : PairwiseDistinct5 p1 p2 p5 p3 p4 :=
          ⟨h12, h15, h13, h14, h25, h23, h24, h35.symm, h45.symm, h34⟩
        refine ⟨(p1, p2, p5, p3, p4), ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨hd2, h5lt3, lt_trans h5lt3 h3lt4⟩⟩
        · exact ax5Clause_rot p1 p2 p5 p3 p4 hd2
    · rcases lt_or_gt_of_ne h45 with h4lt5 | h5lt4
      · have hd1 : PairwiseDistinct5 p1 p2 p4 p5 p3 :=
          ⟨h12, h14, h15, h13, h24, h25, h23, h45, h34.symm, h35.symm⟩
        refine ⟨(p1, p2, p4, p5, p3), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hd1, h4lt5, h4lt3⟩⟩
        · exact (ax5Clause_rot p1 p2 p3 p4 p5 hd0).symm
      · have hd2 : PairwiseDistinct5 p1 p2 p5 p3 p4 :=
          ⟨h12, h15, h13, h14, h25, h23, h24, h35.symm, h45.symm, h34⟩
        refine ⟨(p1, p2, p5, p3, p4), ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨hd2, lt_trans h5lt4 h4lt3, h5lt4⟩⟩
        · exact ax5Clause_rot p1 p2 p5 p3 p4 hd2

/-- Underlying unordered triple of vertices of a canonical SAT literal. -/
def litVerts {n : ℕ} (l : Lit n) : Finset (Fin n) :=
  {l.1.1.1, l.1.1.2.1, l.1.1.2.2}

lemma litVerts_litOf {n : ℕ} (a b c : Fin n) (h : PairwiseDistinct3 a b c) (pos : Bool) :
    litVerts (litOf a b c h pos) = {a, b, c} := by
  unfold litOf litVerts
  rcases lt_or_gt_of_ne h.1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h.2.2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h.2.1 with h3 | h3
  all_goals try exact absurd (lt_trans h1 h2) (lt_asymm h3)
  all_goals try exact absurd (lt_trans h2 h1) (lt_asymm h3)
  all_goals simp_all [lt_asymm]
  all_goals (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

lemma litOf_inj_pos {n : ℕ} (a b c : Fin n) (h : PairwiseDistinct3 a b c) (p1 p2 : Bool)
    (heq : litOf a b c h p1 = litOf a b c h p2) : p1 = p2 := by
  unfold litOf at heq
  split_ifs at heq <;> cases p1 <;> cases p2 <;> simp_all

lemma ax5Clause_inj {n : ℕ}
    {p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 : Fin n}
    (hp : PairwiseDistinct5 p1 p2 p3 p4 p5) (hp34 : p3 < p4) (hp35 : p3 < p5)
    (hq : PairwiseDistinct5 q1 q2 q3 q4 q5) (hq34 : q3 < q4) (hq35 : q3 < q5)
    (heq : ax5Clause p1 p2 p3 p4 p5 hp = ax5Clause q1 q2 q3 q4 q5 hq) :
    (p1, p2, p3, p4, p5) = (q1, q2, q3, q4, q5) := by
  rcases hp with ⟨hp12, hp13, hp14, hp15, hp23, hp24, hp25, hp34n, hp35n, hp45⟩
  rcases hq with ⟨hq12, hq13, hq14, hq15, hq23, hq24, hq25, hq34n, hq35n, hq45⟩
  have hmem_all_q : ∀ l ∈ ax5Clause p1 p2 p3 p4 p5 ⟨hp12, hp13, hp14, hp15, hp23, hp24, hp25, hp34n, hp35n, hp45⟩,
      q1 ∈ litVerts l := by
    intro l hl
    rw [heq] at hl
    unfold ax5Clause at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [litVerts_litOf] <;> simp
  have hq1_123 : q1 ∈ ({p1, p2, p3} : Finset (Fin n)) := by
    have hm := hmem_all_q (litOf p1 p2 p3 ⟨hp12, hp13, hp23⟩ false) (by unfold ax5Clause; simp)
    rwa [litVerts_litOf] at hm
  have hq1_145 : q1 ∈ ({p1, p4, p5} : Finset (Fin n)) := by
    have hm := hmem_all_q (litOf p1 p4 p5 ⟨hp14, hp15, hp45⟩ false) (by unfold ax5Clause; simp)
    rwa [litVerts_litOf] at hm
  have h1 : p1 = q1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_123 hq1_145
    rcases hq1_123 with rfl | rfl | rfl <;> rcases hq1_145 with h | h | h
    all_goals first | rfl |
      exact absurd h.symm hp12 | exact absurd h hp24 | exact absurd h hp25 |
      exact absurd h.symm hp13 | exact absurd h hp34n | exact absurd h hp35n
  subst h1
  -- Vertex support {p1, p2, p3, p4, p5} = {p1, q2, q3, q4, q5}
  have hsub_p : ∀ l ∈ ax5Clause p1 p2 p3 p4 p5 ⟨hp12, hp13, hp14, hp15, hp23, hp24, hp25, hp34n, hp35n, hp45⟩,
      litVerts l ⊆ ({p1, p2, p3, p4, p5} : Finset (Fin n)) := by
    intro l hl
    unfold ax5Clause at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [litVerts_litOf] <;> intro x hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
  have hsub_q : ∀ l ∈ ax5Clause p1 q2 q3 q4 q5 ⟨hq12, hq13, hq14, hq15, hq23, hq24, hq25, hq34n, hq35n, hq45⟩,
      litVerts l ⊆ ({p1, q2, q3, q4, q5} : Finset (Fin n)) := by
    intro l hl
    unfold ax5Clause at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [litVerts_litOf] <;> intro x hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> tauto
  have hq_in_p : ∀ v ∈ ({q2, q3, q4, q5} : Finset (Fin n)), v ∈ ({p2, p3, p4, p5} : Finset (Fin n)) := by
    intro v hv
    have hp_all : PairwiseDistinct5 p1 p2 p3 p4 p5 :=
      ⟨hp12, hp13, hp14, hp15, hp23, hp24, hp25, hp34n, hp35n, hp45⟩
    have hv_full : v ∈ ({p1, p2, p3, p4, p5} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv2 | hv3 | hv4 | hv5
      · rw [hv2]
        have hm : litOf p1 q2 q3 ⟨hq12, hq13, hq23⟩ false ∈ ax5Clause p1 p2 p3 p4 p5 hp_all := by
          rw [heq]; unfold ax5Clause; simp
        exact hsub_p _ hm (by rw [litVerts_litOf]; simp)
      · rw [hv3]
        have hm : litOf p1 q2 q3 ⟨hq12, hq13, hq23⟩ false ∈ ax5Clause p1 p2 p3 p4 p5 hp_all := by
          rw [heq]; unfold ax5Clause; simp
        exact hsub_p _ hm (by rw [litVerts_litOf]; simp)
      · rw [hv4]
        have hm : litOf p1 q2 q4 ⟨hq12, hq14, hq24⟩ false ∈ ax5Clause p1 p2 p3 p4 p5 hp_all := by
          rw [heq]; unfold ax5Clause; simp
        exact hsub_p _ hm (by rw [litVerts_litOf]; simp)
      · rw [hv5]
        have hm : litOf p1 q2 q5 ⟨hq12, hq15, hq25⟩ false ∈ ax5Clause p1 p2 p3 p4 p5 hp_all := by
          rw [heq]; unfold ax5Clause; simp
        exact hsub_p _ hm (by rw [litVerts_litOf]; simp)
    have hvp1 : v ≠ p1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> [exact hq12.symm; exact hq13.symm; exact hq14.symm; exact hq15.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_full ⊢
    rcases hv_full with rfl | h | h | h | h
    · exact absurd rfl hvp1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hp_in_q : ∀ v ∈ ({p2, p3, p4, p5} : Finset (Fin n)), v ∈ ({q2, q3, q4, q5} : Finset (Fin n)) := by
    intro v hv
    have hq_all : PairwiseDistinct5 p1 q2 q3 q4 q5 :=
      ⟨hq12, hq13, hq14, hq15, hq23, hq24, hq25, hq34n, hq35n, hq45⟩
    have hv_full : v ∈ ({p1, q2, q3, q4, q5} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv2 | hv3 | hv4 | hv5
      · rw [hv2]
        have hm : litOf p1 p2 p3 ⟨hp12, hp13, hp23⟩ false ∈ ax5Clause p1 q2 q3 q4 q5 hq_all := by
          rw [← heq]; unfold ax5Clause; simp
        exact hsub_q _ hm (by rw [litVerts_litOf]; simp)
      · rw [hv3]
        have hm : litOf p1 p2 p3 ⟨hp12, hp13, hp23⟩ false ∈ ax5Clause p1 q2 q3 q4 q5 hq_all := by
          rw [← heq]; unfold ax5Clause; simp
        exact hsub_q _ hm (by rw [litVerts_litOf]; simp)
      · rw [hv4]
        have hm : litOf p1 p2 p4 ⟨hp12, hp14, hp24⟩ false ∈ ax5Clause p1 q2 q3 q4 q5 hq_all := by
          rw [← heq]; unfold ax5Clause; simp
        exact hsub_q _ hm (by rw [litVerts_litOf]; simp)
      · rw [hv5]
        have hm : litOf p1 p2 p5 ⟨hp12, hp15, hp25⟩ false ∈ ax5Clause p1 q2 q3 q4 q5 hq_all := by
          rw [← heq]; unfold ax5Clause; simp
        exact hsub_q _ hm (by rw [litVerts_litOf]; simp)
    have hvp1 : v ≠ p1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> [exact hp12.symm; exact hp13.symm; exact hp14.symm; exact hp15.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_full ⊢
    rcases hv_full with rfl | h | h | h | h
    · exact absurd rfl hvp1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  -- Helper: check sign mismatch on a matching vertex triple
  have hno_flip : ∀ (u v : Fin n) (huv : PairwiseDistinct3 p1 u v) (pos : Bool),
      litOf p1 u v huv (!pos) ≠ litOf p1 u v huv pos := by
    intro u v huv pos h
    have := litOf_inj_pos p1 u v huv (!pos) pos h
    cases pos <;> cases this
  -- Prove p2 = q2
  have h2 : p2 = q2 := by
    by_contra hne
    have hp2_q345 : p2 = q3 ∨ p2 = q4 ∨ p2 = q5 := by
      have hm := hp_in_q p2 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact absurd h hne
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hlit_in : litOf p1 q2 p2 ⟨hq12, hp12, Ne.symm hne⟩ false ∈
        ax5Clause p1 p2 p3 p4 p5 ⟨hp12, hp13, hp14, hp15, hp23, hp24, hp25, hp34n, hp35n, hp45⟩ := by
      rw [heq]
      unfold ax5Clause
      rcases hp2_q345 with rfl | rfl | rfl <;> simp
    rw [litOf_swap23 p1 p2 q2 ⟨hp12, hq12, hne⟩ false] at hlit_in
    -- Now litOf p1 p2 q2 _ true ∈ ax5Clause p1 p2 p3 p4 p5
    have hq2_p345 : q2 = p3 ∨ q2 = p4 ∨ q2 = p5 := by
      have hm := hq_in_p q2 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact absurd h.symm hne
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    unfold ax5Clause at hlit_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlit_in
    have hcontra : ∀ (x y : Fin n) (hxy : PairwiseDistinct3 p1 x y) (b : Bool),
        litOf p1 p2 q2 ⟨hp12, hq12, hne⟩ true = litOf p1 x y hxy b →
        ({p1, p2, q2} : Finset (Fin n)) = {p1, x, y} := by
      intro x y hxy b hm
      have hv := congrArg litVerts hm
      simpa only [litVerts_litOf] using hv
    rcases hlit_in with hm | hm | hm | hm | hm | hm
    · have hv := hcontra p2 p3 _ false hm
      have hp3 : p3 ∈ ({p1, p2, q2} : Finset (Fin n)) := by rw [hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp3
      have hq2eq : q2 = p3 := by rcases hp3 with h | h | h; exact absurd h.symm hp13; exact absurd h.symm hp23; exact h.symm
      subst hq2eq
      exact hno_flip p2 q2 ⟨hp12, hq12, hne⟩ false hm
    · have hv := hcontra p2 p4 _ false hm
      have hp4 : p4 ∈ ({p1, p2, q2} : Finset (Fin n)) := by rw [hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp4
      have hq2eq : q2 = p4 := by rcases hp4 with h | h | h; exact absurd h.symm hp14; exact absurd h.symm hp24; exact h.symm
      subst hq2eq
      exact hno_flip p2 q2 ⟨hp12, hq12, hne⟩ false hm
    · have hv := hcontra p2 p5 _ false hm
      have hp5 : p5 ∈ ({p1, p2, q2} : Finset (Fin n)) := by rw [hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp5
      have hq2eq : q2 = p5 := by rcases hp5 with h | h | h; exact absurd h.symm hp15; exact absurd h.symm hp25; exact h.symm
      subst hq2eq
      exact hno_flip p2 q2 ⟨hp12, hq12, hne⟩ false hm
    · have hv := hcontra p3 p4 _ false hm
      have hp2m : p2 ∈ ({p1, p3, p4} : Finset (Fin n)) := by rw [← hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2m
      rcases hp2m with h | h | h
      · exact hp12 h.symm
      · exact hp23 h
      · exact hp24 h
    · have hv := hcontra p4 p5 _ false hm
      have hp2m : p2 ∈ ({p1, p4, p5} : Finset (Fin n)) := by rw [← hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2m
      rcases hp2m with h | h | h
      · exact hp12 h.symm
      · exact hp24 h
      · exact hp25 h
    · have hv := hcontra p3 p5 _ true hm
      have hp2m : p2 ∈ ({p1, p3, p5} : Finset (Fin n)) := by rw [← hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2m
      rcases hp2m with h | h | h
      · exact hp12 h.symm
      · exact hp23 h
      · exact hp25 h
  subst h2
  -- Now {p3, p4, p5} = {q3, q4, q5}
  have hq3_in : q3 ∈ ({p3, p4, p5} : Finset (Fin n)) := by
    have hm := hq_in_p q3 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h | h
    · exact absurd h.symm hq23
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hp3_in : p3 ∈ ({q3, q4, q5} : Finset (Fin n)) := by
    have hm := hp_in_q p3 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h | h
    · exact absurd h.symm hp23
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h3 : p3 = q3 := by
    have hle1 : p3 ≤ q3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq3_in
      rcases hq3_in with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hp34
      · exact le_of_lt hp35
    have hle2 : q3 ≤ p3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_in
      rcases hp3_in with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hq34
      · exact le_of_lt hq35
    exact le_antisymm hle1 hle2
  subst h3
  -- Finally {p4, p5} = {q4, q5}
  have hq4_in : q4 = p4 ∨ q4 = p5 := by
    have hm := hq_in_p q4 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact absurd h.symm hq24
    · exact absurd h.symm hq34n
    · exact Or.inl h
    · exact Or.inr h
  have hq5_in : q5 = p4 ∨ q5 = p5 := by
    have hm := hq_in_p q5 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact absurd h.symm hq25
    · exact absurd h.symm hq35n
    · exact Or.inl h
    · exact Or.inr h
  have h4 : p4 = q4 := by
    rcases hq4_in with h | h
    · exact h.symm
    · exfalso
      -- If q4 = p5, then litOf p1 p3 p5 _ false ∈ ax5Clause p1 p2 p3 p4 p5, contradicting true!
      have hlit_in : litOf p1 p3 p5 ⟨hp13, hp15, hp35n⟩ false ∈
          ax5Clause p1 p2 p3 p4 p5 ⟨hp12, hp13, hp14, hp15, hp23, hp24, hp25, hp34n, hp35n, hp45⟩ := by
        rw [heq]
        unfold ax5Clause
        have h' : litOf p1 p3 p5 ⟨hp13, hp15, hp35n⟩ false = litOf p1 p3 q4 ⟨hp13, hq14, hq34n⟩ false := by
          subst h; rfl
        rw [h']; simp
      unfold ax5Clause at hlit_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlit_in
      have hcontra : ∀ (x y : Fin n) (hxy : PairwiseDistinct3 p1 x y) (b : Bool),
          litOf p1 p3 p5 ⟨hp13, hp15, hp35n⟩ false = litOf p1 x y hxy b →
          ({p1, p3, p5} : Finset (Fin n)) = {p1, x, y} := by
        intro x y hxy b hm
        have hv := congrArg litVerts hm
        simpa only [litVerts_litOf] using hv
      rcases hlit_in with hm | hm | hm | hm | hm | hm
      · have hv := hcontra p2 p3 _ false hm
        have hp2m : p2 ∈ ({p1, p3, p5} : Finset (Fin n)) := by rw [hv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2m
        rcases hp2m with h' | h' | h'; exact hp12 h'.symm; exact hp23 h'; exact hp25 h'
      · have hv := hcontra p2 p4 _ false hm
        have hp2m : p2 ∈ ({p1, p3, p5} : Finset (Fin n)) := by rw [hv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2m
        rcases hp2m with h' | h' | h'; exact hp12 h'.symm; exact hp23 h'; exact hp25 h'
      · have hv := hcontra p2 p5 _ false hm
        have hp2m : p2 ∈ ({p1, p3, p5} : Finset (Fin n)) := by rw [hv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2m
        rcases hp2m with h' | h' | h'; exact hp12 h'.symm; exact hp23 h'; exact hp25 h'
      · have hv := hcontra p3 p4 _ false hm
        have hp4m : p4 ∈ ({p1, p3, p5} : Finset (Fin n)) := by rw [hv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp4m
        rcases hp4m with h' | h' | h'; exact hp14 h'.symm; exact hp34n h'.symm; exact hp45 h'
      · have hv := hcontra p4 p5 _ false hm
        have hp4m : p4 ∈ ({p1, p3, p5} : Finset (Fin n)) := by rw [hv]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp4m
        rcases hp4m with h' | h' | h'; exact hp14 h'.symm; exact hp34n h'.symm; exact hp45 h'
      · exact hno_flip p3 p5 ⟨hp13, hp15, hp35n⟩ true hm
  subst h4
  have h5 : p5 = q5 := by
    rcases hq5_in with h | h
    · exact absurd h.symm hq45
    · exact h.symm
  subst h5
  rfl

lemma card_fullTuples5 (n : ℕ) :
    (fullTuples5 n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  have hcard : ∀ (S : Finset (Fin n)),
      (fullTuples5 n).card =
        ∑ p1 ∈ (Finset.univ : Finset (Fin n)),
        ∑ p2 ∈ (Finset.univ : Finset (Fin n)).erase p1,
        ∑ p3 ∈ ((Finset.univ : Finset (Fin n)).erase p1).erase p2,
        ∑ p4 ∈ (((Finset.univ : Finset (Fin n)).erase p1).erase p2).erase p3,
        (((((Finset.univ : Finset (Fin n)).erase p1).erase p2).erase p3).erase p4).card := by
    intro _
    rw [Finset.card_eq_sum_ones]
    have hfull : fullTuples5 n =
        (Finset.univ : Finset (Fin n)).biUnion fun p1 =>
        ((Finset.univ : Finset (Fin n)).erase p1).biUnion fun p2 =>
        (((Finset.univ : Finset (Fin n)).erase p1).erase p2).biUnion fun p3 =>
        ((((Finset.univ : Finset (Fin n)).erase p1).erase p2).erase p3).biUnion fun p4 =>
        (((((Finset.univ : Finset (Fin n)).erase p1).erase p2).erase p3).erase p4).image
          fun p5 => (p1, p2, p3, p4, p5) := by
      ext ⟨p1, p2, p3, p4, p5⟩
      simp only [fullTuples5, Finset.mem_filter, Finset.mem_univ, true_and,
        PairwiseDistinct5, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq,
        and_true]
      constructor
      · rintro ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
        exact ⟨p1, ⟨p2, h12.symm, ⟨p3, ⟨h23.symm, h13.symm⟩,
          ⟨p4, ⟨h34.symm, h24.symm, h14.symm⟩,
            ⟨p5, ⟨h45.symm, h35.symm, h25.symm, h15.symm⟩, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩⟩
      · rintro ⟨_, _, h21, _, ⟨h32, h31⟩, _, ⟨h43, h42, h41⟩, _, ⟨h54, h53, h52, h51⟩, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨h21.symm, h31.symm, h41.symm, h51.symm, h32.symm, h42.symm, h52.symm,
               h43.symm, h53.symm, h54.symm⟩
    rw [hfull]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro p1 _
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro p2 _
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl; intro p3 _
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro p4 _
            rw [Finset.sum_image]
            · simp
            · intro a _ b _ h; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2
          · intro a _ b _ hab
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hxa hxb
            simp only [Finset.mem_image] at hxa hxb
            rcases hxa with ⟨_, _, rfl⟩
            rcases hxb with ⟨_, _, h⟩
            exact hab (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1.symm
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hxa hxb
          simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
          rcases hxa with ⟨_, _, _, _, rfl⟩
          rcases hxb with ⟨_, _, _, _, h⟩
          exact hab (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
        rcases hxa with ⟨_, _, _, _, _, _, rfl⟩
        rcases hxb with ⟨_, _, _, _, _, _, h⟩
        exact hab (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
      rcases hxa with ⟨_, _, _, _, _, _, _, _, rfl⟩
      rcases hxb with ⟨_, _, _, _, _, _, _, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  rw [hcard Finset.univ]
  trans ∑ p1 ∈ (Finset.univ : Finset (Fin n)),
        ∑ p2 ∈ (Finset.univ : Finset (Fin n)).erase p1,
        ∑ p3 ∈ ((Finset.univ : Finset (Fin n)).erase p1).erase p2,
        ∑ p4 ∈ (((Finset.univ : Finset (Fin n)).erase p1).erase p2).erase p3,
        (n - 4)
  · apply Finset.sum_congr rfl; intro p1 _
    apply Finset.sum_congr rfl; intro p2 hp2
    apply Finset.sum_congr rfl; intro p3 hp3
    apply Finset.sum_congr rfl; intro p4 hp4
    rw [Finset.card_erase_of_mem hp4]
    have hp3' : p3 ∈ (Finset.univ : Finset (Fin n)).erase p1 := (Finset.mem_erase.mp hp3).2
    rw [Finset.card_erase_of_mem hp3, Finset.card_erase_of_mem hp2,
        Finset.card_erase_of_mem (Finset.mem_univ p1), Finset.card_fin]
    omega
  simp only [Finset.sum_const]
  trans ∑ p1 ∈ (Finset.univ : Finset (Fin n)),
        ∑ p2 ∈ (Finset.univ : Finset (Fin n)).erase p1,
        ∑ p3 ∈ ((Finset.univ : Finset (Fin n)).erase p1).erase p2,
        ((n - 3) * (n - 4))
  · apply Finset.sum_congr rfl; intro p1 _
    apply Finset.sum_congr rfl; intro p2 hp2
    apply Finset.sum_congr rfl; intro p3 hp3
    rw [smul_eq_mul, Finset.card_erase_of_mem hp3, Finset.card_erase_of_mem hp2,
        Finset.card_erase_of_mem (Finset.mem_univ p1), Finset.card_fin]
    have : n - 1 - 1 - 1 = n - 3 := by omega
    rw [this]
  simp only [Finset.sum_const]
  trans ∑ p1 ∈ (Finset.univ : Finset (Fin n)),
        ∑ p2 ∈ (Finset.univ : Finset (Fin n)).erase p1,
        ((n - 2) * ((n - 3) * (n - 4)))
  · apply Finset.sum_congr rfl; intro p1 _
    apply Finset.sum_congr rfl; intro p2 hp2
    rw [smul_eq_mul, Finset.card_erase_of_mem hp2,
        Finset.card_erase_of_mem (Finset.mem_univ p1), Finset.card_fin]
    have : n - 1 - 1 = n - 2 := by omega
    rw [this]
  simp only [Finset.sum_const]
  trans ∑ p1 ∈ (Finset.univ : Finset (Fin n)),
        ((n - 1) * ((n - 2) * ((n - 3) * (n - 4))))
  · apply Finset.sum_congr rfl; intro p1 _
    rw [smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ p1), Finset.card_fin]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

lemma card_reducedTuples5_mul_three (n : ℕ) :
    3 * (reducedTuples5 n).card = (fullTuples5 n).card := by
  let rotFn : Fin 3 × (Fin n × Fin n × Fin n × Fin n × Fin n) →
      (Fin n × Fin n × Fin n × Fin n × Fin n) := fun x =>
    let (p1, p2, p3, p4, p5) := x.2
    match x.1.val with
    | 0 => (p1, p2, p3, p4, p5)
    | 1 => (p1, p2, p4, p5, p3)
    | _ => (p1, p2, p5, p3, p4)
  have hbij : ((Finset.univ : Finset (Fin 3)) ×ˢ reducedTuples5 n).card = (fullTuples5 n).card := by
    apply Finset.card_bij (fun x _ => rotFn x)
    · rintro ⟨k, p1, p2, p3, p4, p5⟩ hx
      simp only [Finset.mem_product, Finset.mem_univ, true_and, reducedTuples5,
        Finset.mem_filter] at hx
      rcases hx with ⟨⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩, _, _⟩
      simp only [fullTuples5, Finset.mem_filter, Finset.mem_univ, true_and, rotFn]
      fin_cases k
      · exact ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
      · exact ⟨h12, h14, h15, h13, h24, h25, h23, h45, h34.symm, h35.symm⟩
      · exact ⟨h12, h15, h13, h14, h25, h23, h24, h35.symm, h45.symm, h34⟩
    · rintro ⟨k1, p1, p2, p3, p4, p5⟩ hx1 ⟨k2, q1, q2, q3, q4, q5⟩ hx2 heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, reducedTuples5,
        Finset.mem_filter] at hx1 hx2
      rcases hx1 with ⟨_, hp34, hp35⟩
      rcases hx2 with ⟨_, hq34, hq35⟩
      fin_cases k1 <;> fin_cases k2 <;> simp only [rotFn, Prod.mk.injEq] at heq
      · rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
      · rcases heq with ⟨_, _, rfl, rfl, rfl⟩; exact absurd (lt_trans hp35 hq34) (lt_irrefl _)
      · rcases heq with ⟨_, _, rfl, rfl, rfl⟩; exact absurd (lt_trans hp34 hq35) (lt_irrefl _)
      · rcases heq with ⟨_, _, rfl, rfl, rfl⟩; exact absurd (lt_trans hq35 hp34) (lt_irrefl _)
      · rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
      · rcases heq with ⟨_, _, rfl, rfl, rfl⟩; exact absurd (lt_trans hq34 hp35) (lt_irrefl _)
      · rcases heq with ⟨_, _, rfl, rfl, rfl⟩; exact absurd (lt_trans hq34 hp35) (lt_irrefl _)
      · rcases heq with ⟨_, _, rfl, rfl, rfl⟩; exact absurd (lt_trans hp34 hq35) (lt_irrefl _)
      · rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    · rintro ⟨p1, p2, a, b, c⟩ hy
      simp only [fullTuples5, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨h12, h1a, h1b, h1c, h2a, h2b, h2c, hab, hac, hbc⟩
      rcases lt_or_gt_of_ne hab with hlt_ab | hlt_ba
      · rcases lt_or_gt_of_ne hac with hlt_ac | hlt_ca
        · refine ⟨((0 : Fin 3), (p1, p2, a, b, c)), ?_, rfl⟩
          simp only [Finset.mem_product, Finset.mem_univ, true_and, reducedTuples5,
            Finset.mem_filter]
          exact ⟨⟨h12, h1a, h1b, h1c, h2a, h2b, h2c, hab, hac, hbc⟩, hlt_ab, hlt_ac⟩
        · refine ⟨((1 : Fin 3), (p1, p2, c, a, b)), ?_, rfl⟩
          simp only [Finset.mem_product, Finset.mem_univ, true_and, reducedTuples5,
            Finset.mem_filter]
          exact ⟨⟨h12, h1c, h1a, h1b, h2c, h2a, h2b, hac.symm, hbc.symm, hab⟩,
            hlt_ca, lt_trans hlt_ca hlt_ab⟩
      · rcases lt_or_gt_of_ne hbc with hlt_bc | hlt_cb
        · refine ⟨((2 : Fin 3), (p1, p2, b, c, a)), ?_, rfl⟩
          simp only [Finset.mem_product, Finset.mem_univ, true_and, reducedTuples5,
            Finset.mem_filter]
          exact ⟨⟨h12, h1b, h1c, h1a, h2b, h2c, h2a, hbc, hab.symm, hac.symm⟩,
            hlt_bc, hlt_ba⟩
        · refine ⟨((1 : Fin 3), (p1, p2, c, a, b)), ?_, rfl⟩
          simp only [Finset.mem_product, Finset.mem_univ, true_and, reducedTuples5,
            Finset.mem_filter]
          exact ⟨⟨h12, h1c, h1a, h1b, h2c, h2a, h2b, hac.symm, hbc.symm, hab⟩,
            lt_trans hlt_cb hlt_ba, hlt_cb⟩
  rw [Finset.card_product, Finset.card_fin] at hbij
  exact hbij

/-- **Theorem 2.1 (Universal Exact Clause Count Formula for All `n`):**
For every `n : ℕ`, the exact number of distinct normalized Knuth `AX5` clauses (equal to
the reduced clause set) is `n(n - 1)(n - 2)(n - 3)(n - 4) / 3`. -/
theorem thm2_1_clause_card_formula (n : ℕ) :
    (reducedAX5Clauses n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3 ∧
    (fullAX5Clauses n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3 := by
  have hcard_red : (reducedAX5Clauses n).card = (reducedTuples5 n).card := by
    unfold reducedAX5Clauses
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · rintro ⟨⟨p1, p2, p3, p4, p5⟩, hp⟩ ⟨⟨q1, q2, q3, q4, q5⟩, hq⟩ heq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hteq := ax5Clause_inj hp'.1 hp'.2.1 hp'.2.2 hq'.1 hq'.2.1 hq'.2.2 heq
      exact Subtype.ext hteq
  have hmul : 3 * (reducedAX5Clauses n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
    rw [hcard_red, card_reducedTuples5_mul_three, card_fullTuples5]
  have hdiv : (reducedAX5Clauses n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3 := by
    omega
  refine ⟨hdiv, ?_⟩
  rw [← thm2_1_clause_set_eq n]
  exact hdiv

/-- Exact distinct clause counts at `n = 5` (`40 = 40`) and `n = 6` (`240 = 240`). -/
theorem thm2_1_clause_counts_n5_n6 :
    (reducedAX5Clauses 5).card = 40 ∧ (fullAX5Clauses 5).card = 40 ∧
    (reducedAX5Clauses 6).card = 240 ∧ (fullAX5Clauses 6).card = 240 := by
  have h5 := thm2_1_clause_card_formula 5
  have h6 := thm2_1_clause_card_formula 6
  exact ⟨h5.1, h5.2, h6.1, h6.2⟩

/-! ### 2. Corollary 1.3: Zero-SAT Elimination of Dumitru `w_i = 5` Sub-Cubes under `AX5` -/

/-- The 29 fixed unit clauses of Dumitru's `w_i = 5` wedge on `{0, 1, 2, 3, 4, 5, 6}`
(label `0` = anchor `s_{i-1}`, labels `1..6` = `6`-gon layer `L_i`). -/
def SatisfiesDumitruW5Fixed (χ : SignMap 7) : Prop :=
  -- Within-layer convexity on {1..6} (20 triples)
  (∀ u v w : Fin 7, 1 ≤ u.val → u < v → v < w → χ u v w = true) ∧
  -- First wedge ray: χ(0, 1, x) = + for x ∈ {2..6} (5 triples)
  (∀ x : Fin 7, 2 ≤ x.val → χ 0 1 x = true) ∧
  -- Second wedge ray at w_i = 5: χ(0, 6, x) = - (i.e. χ(0, x, 6) = +) for x ∈ {2..5} (4 triples)
  (∀ x : Fin 7, 2 ≤ x.val → x.val ≤ 5 → χ 0 x 6 = true)

/-- **Corollary 1.3 (Algebraic `AX5` Elimination):**
Any alternating triple system on `7` points satisfying Knuth `AX5` and Dumitru's `29`
fixed `w_i = 5` unit clauses forces ALL `6` remaining triples `χ(0, x, y) = true`
(`2 ≤ x < y ≤ 5`) and makes `{0, …, 6}` an immediate convex `7`-gon. -/
theorem cor1_3_w5_ax5_forces_7gon (χ : SignMap 7)
    (hχ : IsAlternating χ)
    (hax5 : SatisfiesAX5Full χ)
    (hfix : SatisfiesDumitruW5Fixed χ) :
    (∀ x y : Fin 7, 2 ≤ x.val → x < y → y.val ≤ 5 → χ 0 x y = true) ∧
    IsConvexKGonChirotope χ Finset.univ 7 := by
  have hfree : ∀ x y : Fin 7, 2 ≤ x.val → x < y → y.val ≤ 5 → χ 0 x y = true := by
    intro x y hx hxy hy
    -- Apply AX5 to (y, 6, 0, 1, x):
    -- 1. χ(y, 6, 0) = χ(0, y, 6) = +
    -- 2. χ(y, 6, 1) = χ(1, y, 6) = +
    -- 3. χ(y, 6, x) = χ(x, y, 6) = +
    -- 4. χ(y, 0, 1) = χ(0, 1, y) = +
    -- 5. χ(y, 1, x) = χ(1, x, y) = +
    -- => χ(y, 0, x) = χ(0, x, y) = +!
    have hne : ∀ u v : Fin 7, u.val ≠ v.val → u ≠ v := fun u v h heq => h (congrArg Fin.val heq)
    have hpd : PairwiseDistinct5 y 6 0 1 x :=
      ⟨hne y 6 (by simp; omega), hne y 0 (by simp; omega), hne y 1 (by simp; omega),
       hne y x (by omega), hne 6 0 (by decide), hne 6 1 (by decide),
       hne 6 x (by simp; omega), hne 0 1 (by decide), hne 0 x (by simp; omega),
       hne 1 x (by simp; omega)⟩
    have hp1 : χ y 6 0 = true := by
      rw [hχ.1 0 y 6 ⟨hne 0 y (by simp; omega), hne 0 6 (by decide), hne y 6 (by simp; omega)⟩]
      exact hfix.2.2 y (by omega) hy
    have hp2 : χ y 6 1 = true := by
      rw [hχ.1 1 y 6 ⟨hne 1 y (by simp; omega), hne 1 6 (by decide), hne y 6 (by simp; omega)⟩]
      exact hfix.1 1 y 6 (by decide) (Fin.lt_def.mpr (by simp; omega)) (Fin.lt_def.mpr (by simp; omega))
    have hp3 : χ y 6 x = true := by
      rw [hχ.1 x y 6 ⟨hne x y (by omega), hne x 6 (by simp; omega), hne y 6 (by simp; omega)⟩]
      exact hfix.1 x y 6 (by omega) hxy (Fin.lt_def.mpr (by simp; omega))
    have hp4 : χ y 0 1 = true := by
      rw [hχ.rot2 ⟨hne 0 1 (by decide), hne 0 y (by simp; omega), hne 1 y (by simp; omega)⟩]
      exact hfix.2.1 y (by omega)
    have hp5 : χ y 1 x = true := by
      rw [hχ.rot2 ⟨hne 1 x (by simp; omega), hne 1 y (by simp; omega), hne x y (by omega)⟩]
      exact hfix.1 1 x y (by decide) (Fin.lt_def.mpr (by simp; omega)) hxy
    have hres : χ y 0 x = true := hax5 y 6 0 1 x hpd hp1 hp2 hp3 hp4 hp5
    rw [← hχ.rot2 ⟨hne 0 x (by simp; omega), hne 0 y (by simp; omega), hne x y (by omega)⟩]
    exact hres
  have hall : ∀ a b c : Fin 7, a < b → b < c → χ a b c = true := by
    intro a b c hab hbc
    by_cases ha : a.val = 0
    · have ha0 : a = 0 := Fin.ext ha
      subst ha0
      by_cases hb1 : b.val = 1
      · have hb1' : b = 1 := Fin.ext hb1
        subst hb1'
        exact hfix.2.1 c (by omega)
      · by_cases hc6 : c.val = 6
        · have hc6' : c = 6 := Fin.ext hc6
          subst hc6'
          exact hfix.2.2 b (by omega) (by omega)
        · exact hfree b c (by omega) hbc (by omega)
    · exact hfix.1 a b c (by omega) hab hbc
  refine ⟨hfree, by decide, ?_⟩
  intro a _ b _ c _ d _ hab hbc hcd
  have h1 : χ a b c = true := hall a b c hab hbc
  have h2 : χ b c d = true := hall b c d hbc hcd
  have h3 : χ c d a = true := by
    rw [hχ.1 a c d ⟨lt_trans hab hbc |>.ne, (lt_trans (lt_trans hab hbc) hcd).ne, hcd.ne⟩]
    -- Wait: rot (a,c,d) = (c,d,a)? No, rot (a,c,d) = (c,d,a) is rot2! Wait: χ b c a = χ a b c => χ c d a = χ a c d?
    -- Let's check: hχ.1 a c d gives χ c d a = χ a c d! Yes!
    exact hall a c d (lt_trans hab hbc) hcd
  have h4 : χ d a b = true := by
    rw [hχ.rot2 ⟨hab.ne, (lt_trans hab (lt_trans hbc hcd)).ne, (lt_trans hbc hcd).ne⟩]
    exact hall a b d hab (lt_trans hbc hcd)
  simp [cyc4Pattern, isConvexCyc4, h1, h2, h3, h4]

/-- Build the 7-point alternating completion indexed by `mask : Fin 64` for the 6 free
triples `(0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5), (0, 4, 5)`. -/
def w5Completion (mask : Fin 64) : SignMap 7 :=
  altOfOrdered (fun a b c =>
    if a == 0 && 2 ≤ b.val && c.val ≤ 5 then
      let bitIdx : Nat :=
        if b.val == 2 && c.val == 3 then 0
        else if b.val == 2 && c.val == 4 then 1
        else if b.val == 2 && c.val == 5 then 2
        else if b.val == 3 && c.val == 4 then 3
        else if b.val == 3 && c.val == 5 then 4
        else 5
      ((mask.val >>> bitIdx) &&& 1) == 1
    else true)

lemma mem_drop_finRange_iff {n : ℕ} (a b : Fin n) :
    b ∈ (List.finRange n).drop (a.val + 1) ↔ a < b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hget⟩
    rw [List.length_drop, List.length_finRange] at hi
    rw [List.getElem_drop, List.getElem_finRange] at hget
    have hval : a.val + 1 + i = b.val := congrArg Fin.val hget
    exact Fin.lt_def.mpr (by omega)
  · intro hab
    have hval : a.val < b.val := Fin.lt_def.mp hab
    refine ⟨b.val - (a.val + 1), ?_, ?_⟩
    · rw [List.length_drop, List.length_finRange]; omega
    · rw [List.getElem_drop, List.getElem_finRange]
      ext; dsimp; omega

/-- Decidable check for `SatisfiesGeo4` on `SignMap n` (ordered `C(n, 4)` enumeration). -/
def checkGeo4 (n : ℕ) (χ : SignMap n) : Bool :=
  (List.finRange n).all fun a =>
  ((List.finRange n).drop (a.val + 1)).all fun b =>
  ((List.finRange n).drop (b.val + 1)).all fun c =>
  ((List.finRange n).drop (c.val + 1)).all fun d =>
    !isForbiddenCyc4 (cyc4Pattern χ a b c d)

/-- Decidable check for all 4-subsets being convex (i.e. full set is a convex `n`-gon). -/
def checkAllQuadsConvex (n : ℕ) (χ : SignMap n) : Bool :=
  (List.finRange n).all fun a =>
  ((List.finRange n).drop (a.val + 1)).all fun b =>
  ((List.finRange n).drop (b.val + 1)).all fun c =>
  ((List.finRange n).drop (c.val + 1)).all fun d =>
    isConvexCyc4 (cyc4Pattern χ a b c d)

/-- Decidable check for `SatisfiesAX5Reduced` on `SignMap n`. -/
def checkAX5Reduced (n : ℕ) (χ : SignMap n) : Bool :=
  (List.finRange n).all fun p1 =>
  (List.finRange n).all fun p2 =>
    if p1 == p2 then true else
    (List.finRange n).all fun p3 =>
      if p3 == p1 || p3 == p2 then true else
      ((List.finRange n).drop (p3.val + 1)).all fun p4 =>
        if p4 == p1 || p4 == p2 then true else
        ((List.finRange n).drop (p3.val + 1)).all fun p5 =>
          if p5 == p1 || p5 == p2 || p5 == p4 then true else
          !(χ p1 p2 p3 && χ p1 p2 p4 && χ p1 p2 p5 && χ p1 p3 p4 && χ p1 p4 p5) || χ p1 p3 p5

/-- **Corollary 1.3 (`geo4`-Only Contrast & Exhaustive `2^6 = 64` Audit):**
Among all `64` completions of the `6` free triples at `w_i = 5`, `40` satisfy `geo4`
and `39` of those avoid a convex `7`-gon, whereas adding `AX5` leaves `1` valid
CC-system and `0` `7`-gon-free completions. Also certifies the concrete `ℤ²` witness
`((0,0), (10,0), (5,5), (2,1))` for the `++-+` cyclic pattern. -/
theorem cor1_3_64_completions :
    ((List.finRange 64).filter (fun m => checkGeo4 7 (w5Completion m))).length = 40 ∧
    ((List.finRange 64).filter (fun m =>
      checkGeo4 7 (w5Completion m) && !checkAllQuadsConvex 7 (w5Completion m))).length = 39 ∧
    ((List.finRange 64).filter (fun m =>
      checkGeo4 7 (w5Completion m) && checkAX5Reduced 7 (w5Completion m))).length = 1 ∧
    ((List.finRange 64).filter (fun m =>
      checkGeo4 7 (w5Completion m) && checkAX5Reduced 7 (w5Completion m) &&
      !checkAllQuadsConvex 7 (w5Completion m))).length = 0 := by
  decide +kernel

/-- Concrete `ℤ²` realizability of the cyclic `++-+` 4-tuple on
`a = (0,0), s = (10,0), t = (5,5), t' = (2,1)` showing `geo4` alone cannot forbid it. -/
theorem cor1_3_geo4_z2_quad :
    let a : ℝ × ℝ := (0, 0)
    let s : ℝ × ℝ := (10, 0)
    let t : ℝ × ℝ := (5, 5)
    let t' : ℝ × ℝ := (2, 1)
    0 < orient2d a s t ∧ 0 < orient2d s t t' ∧ orient2d t t' a < 0 ∧ 0 < orient2d t' a s := by
  simp only [orient2d]
  norm_num

/-! ### 3. Theorem 2.2: Exact `n = 5` Hierarchy & `ES_T(4) = 9` -/

/-- Index `0..9` of a sorted triple `a < b < c` in `Fin 5`. -/
def tripleIdx5 (a b c : Fin 5) : Nat :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 1, 4 => 2
  | 0, 2, 3 => 3 | 0, 2, 4 => 4 | 0, 3, 4 => 5
  | 1, 2, 3 => 6 | 1, 2, 4 => 7 | 1, 3, 4 => 8
  | _, _, _ => 9

/-- Alternating triple system on `Fin 5` from 10 explicit booleans. -/
def signMap5OfBools (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : SignMap 5 :=
  altOfOrdered (fun a b c =>
    match a.val, b.val, c.val with
    | 0, 1, 2 => b0 | 0, 1, 3 => b1 | 0, 1, 4 => b2
    | 0, 2, 3 => b3 | 0, 2, 4 => b4 | 0, 3, 4 => b5
    | 1, 2, 3 => b6 | 1, 2, 4 => b7 | 1, 3, 4 => b8
    | _, _, _ => b9)

/-- Alternating triple system on `Fin 5` encoded by a 10-bit mask `m : Fin 1024`. -/
def signMap5OfMask (m : Fin 1024) : SignMap 5 :=
  let v := m.val
  signMap5OfBools
    (v.testBit 0) (v.testBit 1) (v.testBit 2) (v.testBit 3) (v.testBit 4)
    (v.testBit 5) (v.testBit 6) (v.testBit 7) (v.testBit 8) (v.testBit 9)

/-- Decidable check for `NoConvexKGonChirotope χ 4` on `Fin 5`. -/
def checkNoConvex4On5 (χ : SignMap 5) : Bool :=
  (List.finRange 5).all fun a =>
  ((List.finRange 5).drop (a.val + 1)).all fun b =>
  ((List.finRange 5).drop (b.val + 1)).all fun c =>
  ((List.finRange 5).drop (c.val + 1)).all fun d =>
    !isConvexCyc4 (cyc4Pattern χ a b c d)

/-- Decidable check for `IsRank3Signotope` on `Fin 5`. -/
def checkSignotope5 (χ : SignMap 5) : Bool :=
  (List.finRange 5).all fun a =>
  ((List.finRange 5).drop (a.val + 1)).all fun b =>
  ((List.finRange 5).drop (b.val + 1)).all fun c =>
  ((List.finRange 5).drop (c.val + 1)).all fun d =>
    isSignotopeQuad (χ a b c) (χ a b d) (χ a c d) (χ b c d)

/-- Single-pass 7-counter accumulator for the `n = 5` hierarchy census. -/
def censusN5 (ms : List (Fin 1024)) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ms.foldr (fun m acc =>
    let χ := signMap5OfMask m
    let g := checkGeo4 5 χ
    let a := checkAX5Reduced 5 χ
    let s := checkSignotope5 χ
    let n4 := checkNoConvex4On5 χ
    (acc.1 + (if g then 1 else 0),
     acc.2.1 + (if a then 1 else 0),
     acc.2.2.1 + (if g && a then 1 else 0),
     acc.2.2.2.1 + (if s then 1 else 0),
     acc.2.2.2.2.1 + (if n4 then 1 else 0),
     acc.2.2.2.2.2.1 + (if g && n4 then 1 else 0),
     acc.2.2.2.2.2.2 + (if a && n4 then 1 else 0))) (0, 0, 0, 0, 0, 0, 0)

lemma censusN5_eq_filters (ms : List (Fin 1024)) :
    censusN5 ms =
      ((ms.filter (fun m => checkGeo4 5 (signMap5OfMask m))).length,
       (ms.filter (fun m => checkAX5Reduced 5 (signMap5OfMask m))).length,
       (ms.filter (fun m => checkGeo4 5 (signMap5OfMask m) && checkAX5Reduced 5 (signMap5OfMask m))).length,
       (ms.filter (fun m => checkSignotope5 (signMap5OfMask m))).length,
       (ms.filter (fun m => checkNoConvex4On5 (signMap5OfMask m))).length,
       (ms.filter (fun m => checkGeo4 5 (signMap5OfMask m) && checkNoConvex4On5 (signMap5OfMask m))).length,
       (ms.filter (fun m => checkAX5Reduced 5 (signMap5OfMask m) && checkNoConvex4On5 (signMap5OfMask m))).length) := by
  induction ms with
  | nil => rfl
  | cons m tl ih =>
    simp only [censusN5, List.foldr_cons, List.filter_cons] at ih ⊢
    rw [ih]
    cases checkGeo4 5 (signMap5OfMask m) <;>
      cases checkAX5Reduced 5 (signMap5OfMask m) <;>
      cases checkSignotope5 (signMap5OfMask m) <;>
      cases checkNoConvex4On5 (signMap5OfMask m) <;>
      simp [Nat.add_comm]

/-- **Theorem 2.2 (Exact `n = 5` Axiom Hierarchy Census across all `2^10 = 1,024` systems):**
`geo4 = 544`, `AX5 = 384`, `CC = 264`, `rank-3 signotopes = 62`,
and `0` `4`-gon-free systems under either `geo4` alone or `AX5` alone (`80` in Tier 0). -/
theorem thm2_2_axiom_hierarchy_n5 :
    ((List.finRange 1024).filter (fun m => checkGeo4 5 (signMap5OfMask m))).length = 544 ∧
    ((List.finRange 1024).filter (fun m => checkAX5Reduced 5 (signMap5OfMask m))).length = 384 ∧
    ((List.finRange 1024).filter (fun m =>
      checkGeo4 5 (signMap5OfMask m) && checkAX5Reduced 5 (signMap5OfMask m))).length = 264 ∧
    ((List.finRange 1024).filter (fun m => checkSignotope5 (signMap5OfMask m))).length = 62 ∧
    ((List.finRange 1024).filter (fun m => checkNoConvex4On5 (signMap5OfMask m))).length = 80 ∧
    ((List.finRange 1024).filter (fun m =>
      checkGeo4 5 (signMap5OfMask m) && checkNoConvex4On5 (signMap5OfMask m))).length = 0 ∧
    ((List.finRange 1024).filter (fun m =>
      checkAX5Reduced 5 (signMap5OfMask m) && checkNoConvex4On5 (signMap5OfMask m))).length = 0 := by
  have h : censusN5 (List.finRange 1024) = (544, 384, 264, 62, 80, 0, 0) := by decide +kernel
  rw [censusN5_eq_filters] at h
  rcases Prod.mk.inj h with ⟨h1, h⟩
  rcases Prod.mk.inj h with ⟨h2, h⟩
  rcases Prod.mk.inj h with ⟨h3, h⟩
  rcases Prod.mk.inj h with ⟨h4, h⟩
  rcases Prod.mk.inj h with ⟨h5, h⟩
  rcases Prod.mk.inj h with ⟨h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

def hornerBit (b : Bool) (r : ℕ) : ℕ := b.toNat + 2 * r

lemma hornerBit_lt {b : Bool} {r B : ℕ} (hr : r < B) :
    hornerBit b r < 2 * B := by
  cases b <;> simp [hornerBit] <;> omega

lemma testBit_hornerBit_zero (b : Bool) (r : ℕ) :
    Nat.testBit (hornerBit b r) 0 = b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [hornerBit]

lemma testBit_hornerBit_succ (b : Bool) (r k : ℕ) :
    Nat.testBit (hornerBit b r) (k + 1) = Nat.testBit r k := by
  rw [Nat.testBit_succ]
  have hdiv : hornerBit b r / 2 = r := by
    cases b
    · simp [hornerBit]
    · simp [hornerBit]; omega
  rw [hdiv]

/-- Horner-encoded 10-bit integer from 10 booleans. -/
def mask10Val (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  hornerBit b0 (hornerBit b1 (hornerBit b2 (hornerBit b3 (hornerBit b4
    (hornerBit b5 (hornerBit b6 (hornerBit b7 (hornerBit b8 b9.toNat))))))))

lemma mask10Val_lt (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    mask10Val b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 < 1024 := by
  have h9 : b9.toNat < 2 := by cases b9 <;> decide
  exact hornerBit_lt (hornerBit_lt (hornerBit_lt (hornerBit_lt (hornerBit_lt
    (hornerBit_lt (hornerBit_lt (hornerBit_lt (hornerBit_lt h9))))))))

/-- Horner-encoded 10-bit mask for any `χ : SignMap 5`. -/
def maskOfSignMap5 (χ : SignMap 5) : Fin 1024 :=
  ⟨mask10Val (χ 0 1 2) (χ 0 1 3) (χ 0 1 4) (χ 0 2 3) (χ 0 2 4)
             (χ 0 3 4) (χ 1 2 3) (χ 1 2 4) (χ 1 3 4) (χ 2 3 4),
   mask10Val_lt _ _ _ _ _ _ _ _ _ _⟩

lemma signMap5OfMask_maskOfSignMap5 (χ : SignMap 5) (hχ : IsAlternating χ)
    (a b c : Fin 5) (hd : PairwiseDistinct3 a b c) :
    signMap5OfMask (maskOfSignMap5 χ) a b c = χ a b c := by
  have hb0 : (maskOfSignMap5 χ).val.testBit 0 = χ 0 1 2 := by
    dsimp only [maskOfSignMap5, mask10Val]; exact testBit_hornerBit_zero _ _
  have hb1 : (maskOfSignMap5 χ).val.testBit 1 = χ 0 1 3 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_zero]
  have hb2 : (maskOfSignMap5 χ).val.testBit 2 = χ 0 1 4 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_zero]
  have hb3 : (maskOfSignMap5 χ).val.testBit 3 = χ 0 2 3 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_zero]
  have hb4 : (maskOfSignMap5 χ).val.testBit 4 = χ 0 2 4 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_zero]
  have hb5 : (maskOfSignMap5 χ).val.testBit 5 = χ 0 3 4 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_zero]
  have hb6 : (maskOfSignMap5 χ).val.testBit 6 = χ 1 2 3 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_zero]
  have hb7 : (maskOfSignMap5 χ).val.testBit 7 = χ 1 2 4 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_zero]
  have hb8 : (maskOfSignMap5 χ).val.testBit 8 = χ 1 3 4 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_zero]
  have hb9 : (maskOfSignMap5 χ).val.testBit 9 = χ 2 3 4 := by
    dsimp only [maskOfSignMap5, mask10Val]
    rw [testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        testBit_hornerBit_succ, testBit_hornerBit_succ, testBit_hornerBit_succ,
        Nat.testBit_zero]
    cases χ 2 3 4 <;> simp
  have hord : ∀ u v w : Fin 5, u < v → v < w →
      signMap5OfMask (maskOfSignMap5 χ) u v w = χ u v w := by
    intro u v w huv hvw
    simp only [signMap5OfMask, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9,
      signMap5OfBools, altOfOrdered, huv, hvw, ↓reduceIte]
    have h1 : u.val < v.val := Fin.lt_def.mp huv
    have h2 : v.val < w.val := Fin.lt_def.mp hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at h1 h2 ⊢
  have halt : IsAlternating (signMap5OfMask (maskOfSignMap5 χ)) :=
    altOfOrdered_isAlternating _
  rcases lt_or_gt_of_ne hd.1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hd.2.2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hd.2.1 with h3 | h3
  · exact hord a b c h1 h2
  · exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))
  · rw [← Bool.not_not (signMap5OfMask _ a b c), ← Bool.not_not (χ a b c)]
    congr 1
    rw [← halt.2 a b c hd, ← hχ.2 a b c hd]
    exact hord a c b h3 h2
  · rw [← halt.rot2 hd, ← hχ.rot2 hd]
    exact hord c a b h3 h1
  · rw [← Bool.not_not (signMap5OfMask _ a b c), ← Bool.not_not (χ a b c)]
    congr 1
    rw [← halt.swap12 hd, ← hχ.swap12 hd]
    exact hord b a c h1 h3
  · rw [← halt.1 a b c hd, ← hχ.1 a b c hd]
    exact hord b c a h2 h3
  · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
  · rw [← Bool.not_not (signMap5OfMask _ a b c), ← Bool.not_not (χ a b c)]
    congr 1
    rw [← halt.swap13 hd, ← hχ.swap13 hd]
    exact hord c b a h2 h1

lemma ordered4_eq_of_mem {n : ℕ} {a b c d x y z w : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hx : x ∈ ({a, b, c, d} : Finset (Fin n)))
    (hy : y ∈ ({a, b, c, d} : Finset (Fin n)))
    (hz : z ∈ ({a, b, c, d} : Finset (Fin n)))
    (hw : w ∈ ({a, b, c, d} : Finset (Fin n))) :
    x = a ∧ y = b ∧ z = c ∧ w = d := by
  have h1 : x = a := by
    by_contra hne
    have hsub : ({x, y, z, w} : Finset (Fin n)) ⊆ {b, c, d} := by
      have ha_lt_x : a < x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hab
        · exact lt_trans hab hbc
        · exact lt_trans (lt_trans hab hbc) hcd
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hx hy hz hw ⊢
      rcases ht with rfl | rfl | rfl | rfl
      · rcases hx with h | h | h | h; exact absurd h hne; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      · rcases hy with h | h | h | h
        · rw [h] at hxy; exact absurd (lt_trans ha_lt_x hxy) (lt_irrefl _)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases hz with h | h | h | h
        · rw [h] at hyz; exact absurd (lt_trans (lt_trans ha_lt_x hxy) hyz) (lt_irrefl _)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases hw with h | h | h | h
        · rw [h] at hzw; exact absurd (lt_trans (lt_trans (lt_trans ha_lt_x hxy) hyz) hzw) (lt_irrefl _)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have hle := Finset.card_le_card hsub
    have hc4 : ({x, y, z, w} : Finset (Fin n)).card = 4 := by
      simp [hxy.ne, (lt_trans hxy hyz).ne, (lt_trans (lt_trans hxy hyz) hzw).ne,
            hyz.ne, (lt_trans hyz hzw).ne, hzw.ne]
    have hc3 : ({b, c, d} : Finset (Fin n)).card ≤ 3 := by
      calc ({b, c, d} : Finset (Fin n)).card
          ≤ ({c, d} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({d} : Finset (Fin n)).card + 1 + 1 := by linarith [Finset.card_insert_le c ({d} : Finset (Fin n))]
        _ = 3 := by simp
    omega
  subst h1
  have h2 : y = b := by
    by_contra hne
    have hy_gt : b < y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact absurd hxy (lt_irrefl _)
      · exact absurd rfl hne
      · exact hbc
      · exact lt_trans hbc hcd
    have hsub : ({y, z, w} : Finset (Fin n)) ⊆ {c, d} := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hy hz hw ⊢
      rcases ht with rfl | rfl | rfl
      · rcases hy with rfl | rfl | h | h
        · exact absurd hxy (lt_irrefl _)
        · exact absurd rfl hne
        · exact Or.inl h
        · exact Or.inr h
      · rcases hz with rfl | rfl | h | h
        · exact absurd (lt_trans hxy hyz) (lt_irrefl _)
        · exact absurd (lt_trans hy_gt hyz) (lt_irrefl _)
        · exact Or.inl h
        · exact Or.inr h
      · rcases hw with rfl | rfl | h | h
        · exact absurd (lt_trans (lt_trans hxy hyz) hzw) (lt_irrefl _)
        · exact absurd (lt_trans (lt_trans hy_gt hyz) hzw) (lt_irrefl _)
        · exact Or.inl h
        · exact Or.inr h
    have hle := Finset.card_le_card hsub
    have hc3 : ({y, z, w} : Finset (Fin n)).card = 3 := by
      simp [hyz.ne, (lt_trans hyz hzw).ne, hzw.ne]
    have hc2 : ({c, d} : Finset (Fin n)).card ≤ 2 := by
      calc ({c, d} : Finset (Fin n)).card
          ≤ ({d} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    omega
  subst h2
  have h3 : z = c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hw
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd (lt_trans hxy hyz) (lt_irrefl _)
    · exact absurd hyz (lt_irrefl _)
    · rfl
    · exfalso
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd (lt_trans (lt_trans hxy hyz) hzw) (lt_irrefl _)
      · exact absurd (lt_trans hyz hzw) (lt_irrefl _)
      · exact absurd (lt_trans hcd hzw) (lt_irrefl _)
      · exact absurd hzw (lt_irrefl _)
  subst h3
  have h4 : w = d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact absurd (lt_trans (lt_trans hxy hyz) hzw) (lt_irrefl _)
    · exact absurd (lt_trans hyz hzw) (lt_irrefl _)
    · exact absurd hzw (lt_irrefl _)
    · rfl
  exact ⟨rfl, rfl, rfl, h4⟩

lemma checkNoConvex4On5_of_no4 (χ : SignMap 5) (hχ : IsAlternating χ)
    (hno4 : NoConvexKGonChirotope χ 4) :
    checkNoConvex4On5 (signMap5OfMask (maskOfSignMap5 χ)) = true := by
  simp only [checkNoConvex4On5, List.all_eq_true, List.mem_finRange, mem_drop_finRange_iff,
    true_implies]
  intro a b h1 c h2 d h3
  have hnc : isConvexCyc4 (cyc4Pattern χ a b c d) = false := by
    by_contra hconv
    have hct : isConvexCyc4 (cyc4Pattern χ a b c d) = true := Bool.eq_true_of_not_eq_false hconv
    let S : Finset (Fin 5) := {a, b, c, d}
    have hScard : S.card = 4 := by
      simp [S, h1.ne, (lt_trans h1 h2).ne, (lt_trans (lt_trans h1 h2) h3).ne,
            h2.ne, (lt_trans h2 h3).ne, h3.ne]
    apply hno4 S
    refine ⟨hScard, ?_⟩
    intro x hx y hy z hz w hw hxy hyz hzw
    rcases ordered4_eq_of_mem h1 h2 h3 hxy hyz hzw hx hy hz hw with ⟨rfl, rfl, rfl, rfl⟩
    exact hct
  have hpat : cyc4Pattern (signMap5OfMask (maskOfSignMap5 χ)) a b c d = cyc4Pattern χ a b c d := by
    simp only [cyc4Pattern]
    rw [signMap5OfMask_maskOfSignMap5 χ hχ a b c ⟨h1.ne, (lt_trans h1 h2).ne, h2.ne⟩,
        signMap5OfMask_maskOfSignMap5 χ hχ b c d ⟨h2.ne, (lt_trans h2 h3).ne, h3.ne⟩,
        signMap5OfMask_maskOfSignMap5 χ hχ c d a
          ⟨h3.ne, (lt_trans h1 h2).ne.symm, (lt_trans (lt_trans h1 h2) h3).ne.symm⟩,
        signMap5OfMask_maskOfSignMap5 χ hχ d a b
          ⟨(lt_trans (lt_trans h1 h2) h3).ne.symm, (lt_trans h2 h3).ne.symm, h1.ne⟩]
  simp [hpat, hnc]

/-- Semantic corollary: `geo4` alone already enforces `ES_{geo4}(4) ≤ 5`. -/
theorem thm2_2_es_geo4_4_le_5 (χ : SignMap 5) (hχ : IsAlternating χ)
    (hg4 : SatisfiesGeo4 χ) : ¬ NoConvexKGonChirotope χ 4 := by
  intro hno4
  let m := maskOfSignMap5 χ
  have hmem : m ∈ (List.finRange 1024).filter (fun m =>
      checkGeo4 5 (signMap5OfMask m) && checkNoConvex4On5 (signMap5OfMask m)) := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange m, ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · simp only [checkGeo4, List.all_eq_true, List.mem_finRange, mem_drop_finRange_iff, true_implies]
      intro a b h1 c h2 d h3
      have hpat : cyc4Pattern (signMap5OfMask m) a b c d = cyc4Pattern χ a b c d := by
        simp only [cyc4Pattern]
        rw [signMap5OfMask_maskOfSignMap5 χ hχ a b c ⟨h1.ne, (lt_trans h1 h2).ne, h2.ne⟩,
            signMap5OfMask_maskOfSignMap5 χ hχ b c d ⟨h2.ne, (lt_trans h2 h3).ne, h3.ne⟩,
            signMap5OfMask_maskOfSignMap5 χ hχ c d a
              ⟨h3.ne, (lt_trans h1 h2).ne.symm, (lt_trans (lt_trans h1 h2) h3).ne.symm⟩,
            signMap5OfMask_maskOfSignMap5 χ hχ d a b
              ⟨(lt_trans (lt_trans h1 h2) h3).ne.symm, (lt_trans h2 h3).ne.symm, h1.ne⟩]
      simp [hpat, hg4 a b c d h1 h2 h3]
    · exact checkNoConvex4On5_of_no4 χ hχ hno4
  have hlen := thm2_2_axiom_hierarchy_n5.2.2.2.2.2.1
  have hpos := List.length_pos_of_mem hmem
  omega

/-- Semantic corollary: `AX5` alone (without `geo4`) already enforces `ES_{AX5}(4) ≤ 5`. -/
theorem thm2_2_es_ax5_4_le_5 (χ : SignMap 5) (hχ : IsAlternating χ)
    (hax5 : SatisfiesAX5Full χ) : ¬ NoConvexKGonChirotope χ 4 := by
  intro hno4
  let m := maskOfSignMap5 χ
  have hmem : m ∈ (List.finRange 1024).filter (fun m =>
      checkAX5Reduced 5 (signMap5OfMask m) && checkNoConvex4On5 (signMap5OfMask m)) := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange m, ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · simp only [checkAX5Reduced, List.all_eq_true, List.mem_finRange, true_implies]
      intro p1 p2
      split_ifs with h12
      · rfl
      · simp only [List.all_eq_true, List.mem_finRange, true_implies]
        intro p3
        split_ifs with h3
        · rfl
        · simp only [List.all_eq_true, mem_drop_finRange_iff]
          intro p4 h34
          split_ifs with h4
          · rfl
          · simp only [List.all_eq_true, mem_drop_finRange_iff]
            intro p5 h35
            split_ifs with h5
            · rfl
            · have h12' : p1 ≠ p2 := by simpa using h12
              have h31 : p3 ≠ p1 ∧ p3 ≠ p2 := by
                simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3; exact h3
              have h41 : p4 ≠ p1 ∧ p4 ≠ p2 := by
                simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h4; exact h4
              have h51 : p5 ≠ p1 ∧ p5 ≠ p2 ∧ p5 ≠ p4 := by
                simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h5
                exact ⟨h5.1.1, h5.1.2, h5.2⟩
              have hpd : PairwiseDistinct5 p1 p2 p3 p4 p5 :=
                ⟨h12', h31.1.symm, h41.1.symm, h51.1.symm, h31.2.symm, h41.2.symm, h51.2.1.symm,
                 h34.ne, h35.ne, h51.2.2.symm⟩
              rcases hpd with ⟨e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
              rw [signMap5OfMask_maskOfSignMap5 χ hχ p1 p2 p3 ⟨e12, e13, e23⟩,
                  signMap5OfMask_maskOfSignMap5 χ hχ p1 p2 p4 ⟨e12, e14, e24⟩,
                  signMap5OfMask_maskOfSignMap5 χ hχ p1 p2 p5 ⟨e12, e15, e25⟩,
                  signMap5OfMask_maskOfSignMap5 χ hχ p1 p3 p4 ⟨e13, e14, e34⟩,
                  signMap5OfMask_maskOfSignMap5 χ hχ p1 p4 p5 ⟨e14, e15, e45⟩,
                  signMap5OfMask_maskOfSignMap5 χ hχ p1 p3 p5 ⟨e13, e15, e35⟩]
              by_cases hprem : (χ p1 p2 p3 && χ p1 p2 p4 && χ p1 p2 p5 && χ p1 p3 p4 && χ p1 p4 p5) = true
              · simp only [Bool.and_eq_true] at hprem
                have hres := hax5 p1 p2 p3 p4 p5
                  ⟨e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩
                  hprem.1.1.1.1 hprem.1.1.1.2 hprem.1.1.2 hprem.1.2 hprem.2
                simp [hres]
              · simp [Bool.eq_false_iff.mpr hprem]
    · exact checkNoConvex4On5_of_no4 χ hχ hno4
  have hlen := thm2_2_axiom_hierarchy_n5.2.2.2.2.2.2
  have hpos := List.length_pos_of_mem hmem
  omega

/-! ### 4. Theorem 2.2 (Part 2): Exact Tier-0 Threshold `ES_T(4) = 9` -/

/-- Helper: integer sign `±1` of a boolean. -/
def bsign (b : Bool) : Int := if b then 1 else -1

/-- Simplicial boundary sum `∂χ(a, b, c, d) = χ(b,c,d) - χ(a,c,d) + χ(a,b,d) - χ(a,b,c)`. -/
def bdySum {n : ℕ} (χ : SignMap n) (a b c d : Fin n) : Int :=
  bsign (χ b c d) - bsign (χ a c d) + bsign (χ a b d) - bsign (χ a b c)

lemma bdySum_eq_zero_iff_convex {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    bdySum χ a b c d = 0 ↔ isConvexCyc4 (cyc4Pattern χ a b c d) = true := by
  have h1 : χ c d a = χ a c d :=
    hχ.1 a c d ⟨(lt_trans hab hbc).ne, (lt_trans (lt_trans hab hbc) hcd).ne, hcd.ne⟩
  have h2 : χ d a b = χ a b d :=
    hχ.rot2 ⟨hab.ne, (lt_trans hab (lt_trans hbc hcd)).ne, (lt_trans hbc hcd).ne⟩
  simp only [bdySum, bsign, cyc4Pattern, isConvexCyc4, h1, h2]
  cases χ a b c <;> cases χ b c d <;> cases χ a c d <;> cases χ a b d <;> decide

lemma bsign_not (b : Bool) : bsign (!b) = -bsign b := by cases b <;> rfl

lemma bdySum_swap12 {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d) :
    bdySum χ b a c d = -bdySum χ a b c d := by
  simp only [bdySum]
  rw [hχ.swap12 ⟨hab, had, hbd⟩, hχ.swap12 ⟨hab, hac, hbc⟩, bsign_not, bsign_not]
  omega

lemma bdySum_swap23 {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    bdySum χ a c b d = -bdySum χ a b c d := by
  simp only [bdySum]
  rw [hχ.swap12 ⟨hbc, hbd, hcd⟩, hχ.2 a b c ⟨hab, hac, hbc⟩, bsign_not, bsign_not]
  omega

lemma bdySum_swap34 {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ)
    {a b c d : Fin n} (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    bdySum χ a b d c = -bdySum χ a b c d := by
  simp only [bdySum]
  rw [hχ.2 b c d ⟨hbc, hbd, hcd⟩, hχ.2 a c d ⟨hac, had, hcd⟩, bsign_not, bsign_not]
  omega

lemma bdySum_ne_zero_of_noConvex4 {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ)
    (hno4 : NoConvexKGonChirotope χ 4)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    bdySum χ a b c d ≠ 0 := by
  -- Sort (a, b, c, d) into strictly increasing order using swaps (which only negate bdySum).
  have hsorted : ∀ x y z w : Fin n, x < y → y < z → z < w → bdySum χ x y z w ≠ 0 := by
    intro x y z w hxy hyz hzw hzero
    have hconv := (bdySum_eq_zero_iff_convex χ hχ hxy hyz hzw).mp hzero
    let S : Finset (Fin n) := {x, y, z, w}
    have hScard : S.card = 4 := by
      simp [S, hxy.ne, (lt_trans hxy hyz).ne, (lt_trans (lt_trans hxy hyz) hzw).ne,
            hyz.ne, (lt_trans hyz hzw).ne, hzw.ne]
    apply hno4 S
    refine ⟨hScard, ?_⟩
    intro p hp q hq r hr s hs hpq hqr hrs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq hr hs
    have hp' : p = x := by rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    have hq' : q = y := by rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    have hr' : r = z := by rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    have hs' : s = w := by rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    subst hp' hq' hr' hs'
    exact hconv
  -- Bubble sort 4 elements via adjacent swaps:
  have step1 : ∀ x y z w : Fin n, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      x < y → bdySum χ x y z w ≠ 0 := by
    have step2 : ∀ x y z w : Fin n, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
        x < y → y < z → bdySum χ x y z w ≠ 0 := by
      intro x y z w hxy hxz hxw hyz hyw hzw h1 h2
      rcases lt_or_gt_of_ne hzw with h3 | h3
      · exact hsorted x y z w h1 h2 h3
      · rw [← neg_ne_zero, ← bdySum_swap34 χ hχ hxy hxz hxw hyz hyw hzw]
        rcases lt_or_gt_of_ne hyw with h4 | h4
        · exact hsorted x y w z h1 h4 h3
        · rw [← neg_ne_zero, ← bdySum_swap23 χ hχ hxy hxw hxz hyw hyz hzw.symm]
          rcases lt_or_gt_of_ne hxw with h5 | h5
          · exact hsorted x w y z h5 h4 h2
          · rw [← neg_ne_zero, ← bdySum_swap12 χ hχ hxw hxy hxz hyw.symm hzw.symm hyz]
            exact hsorted w x y z h5 h1 h2
    intro x y z w hxy hxz hxw hyz hyw hzw h1
    rcases lt_or_gt_of_ne hyz with h2 | h2
    · exact step2 x y z w hxy hxz hxw hyz hyw hzw h1 h2
    · rw [← neg_ne_zero, ← bdySum_swap23 χ hχ hxy hxz hxw hyz hyw hzw]
      rcases lt_or_gt_of_ne hxz with h3 | h3
      · exact step2 x z y w hxz hxy hxw hyz.symm hzw hyw h3 h2
      · rw [← neg_ne_zero, ← bdySum_swap12 χ hχ hxz hxy hxw hyz.symm hzw hyw]
        exact step2 z x y w hxz.symm hyz.symm hzw hxy hxw hyw h3 h1
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact step1 a b c d hab hac had hbc hbd hcd h1
  · rw [← neg_ne_zero, ← bdySum_swap12 χ hχ hab hac had hbc hbd hcd]
    exact step1 b a c d hab.symm hbc hbd hac had hcd h1

/-- Every tournament on `8` vertices contains a transitive `4`-tournament `TT_4`. -/
lemma tournament8_has_tt4 (beats : Fin 8 → Fin 8 → Bool)
    (htourn : ∀ i j : Fin 8, i ≠ j → beats i j = !beats j i) :
    ∃ u v w1 w2 : Fin 8,
      u ≠ v ∧ u ≠ w1 ∧ u ≠ w2 ∧ v ≠ w1 ∧ v ≠ w2 ∧ w1 ≠ w2 ∧
      beats u v = true ∧ beats u w1 = true ∧ beats u w2 = true ∧
      beats v w1 = true ∧ beats v w2 = true ∧ beats w1 w2 = true := by
  -- Sum of out-degrees across all 8 vertices is C(8, 2) = 28 > 3 * 8 = 24.
  let out (x : Fin 8) : Finset (Fin 8) := Finset.univ.filter (fun y => y ≠ x ∧ beats x y = true)
  have hsum : ∑ x : Fin 8, (out x).card = 28 := by
    have hpair : ∑ x : Fin 8, (out x).card =
        ∑ x : Fin 8, ∑ y : Fin 8, if y ≠ x ∧ beats x y = true then 1 else 0 := by
      congr 1; ext x; simp only [out, Finset.card_filter]
    rw [hpair]
    have hdouble :
        2 * (∑ x : Fin 8, ∑ y : Fin 8, if y ≠ x ∧ beats x y = true then 1 else 0) =
        ∑ x : Fin 8, ∑ y : Fin 8, if x ≠ y then 1 else 0 := by
      have hswap :
          (∑ x : Fin 8, ∑ y : Fin 8, if y ≠ x ∧ beats x y = true then 1 else 0) =
          (∑ x : Fin 8, ∑ y : Fin 8, if x ≠ y ∧ beats y x = true then 1 else 0) := by
        rw [Finset.sum_comm]
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      congr 1; ext x
      rw [← Finset.sum_add_distrib]
      congr 1; ext y
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : y ≠ x := Ne.symm hxy
        have ht := htourn x y hxy
        cases hbx : beats x y <;> cases hby : beats y x
        · rw [hbx, hby] at ht; cases ht
        · simp only [hxy, hne, ne_eq, not_false_eq_true, true_and,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [hxy, hne, ne_eq, not_false_eq_true, true_and,
            Bool.false_eq_true, ↓reduceIte]
        · rw [hbx, hby] at ht; cases ht
    have htot : (∑ x : Fin 8, ∑ y : Fin 8, if x ≠ y then 1 else 0) = 56 := by decide
    omega
  -- Some vertex u has out-degree >= 4.
  have hu_ex : ∃ u : Fin 8, 4 ≤ (out u).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ x : Fin 8, (out x).card ≤ ∑ _x : Fin 8, 3 :=
      Finset.sum_le_sum (fun x _ => Nat.le_of_lt_succ (hall x))
    have h24 : (∑ _x : Fin 8, 3) = 24 := by decide
    omega
  rcases hu_ex with ⟨u, hu⟩
  -- Inside S = out u (|S| >= 4), sum of internal out-degrees = |S|(|S|-1)/2 > |S|.
  let S := out u
  let outS (v : Fin 8) : Finset (Fin 8) := S.filter (fun y => y ≠ v ∧ beats v y = true)
  have hsumS : 2 * (∑ v ∈ S, (outS v).card) = S.card * (S.card - 1) := by
    have h1 : ∑ v ∈ S, (outS v).card =
        ∑ v ∈ S, ∑ y ∈ S, if y ≠ v ∧ beats v y = true then 1 else 0 := by
      congr 1; ext v; simp only [outS, Finset.card_filter]
    rw [h1, two_mul]
    have hswap :
        (∑ v ∈ S, ∑ y ∈ S, if y ≠ v ∧ beats v y = true then 1 else 0) =
        (∑ v ∈ S, ∑ y ∈ S, if v ≠ y ∧ beats y v = true then 1 else 0) := by
      rw [Finset.sum_comm]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    have h2 : (∑ v ∈ S, ((∑ y ∈ S, if y ≠ v ∧ beats v y = true then 1 else 0) +
        (∑ y ∈ S, if v ≠ y ∧ beats y v = true then 1 else 0))) =
        ∑ v ∈ S, ∑ y ∈ S, if v ≠ y then 1 else 0 := by
      congr 1; ext v
      rw [← Finset.sum_add_distrib]
      congr 1; ext y
      by_cases hvy : v = y
      · subst hvy; simp
      · have hne : y ≠ v := Ne.symm hvy
        have ht := htourn v y hvy
        cases hbv : beats v y <;> cases hby : beats y v
        · rw [hbv, hby] at ht; cases ht
        · simp only [hvy, hne, ne_eq, not_false_eq_true, true_and,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [hvy, hne, ne_eq, not_false_eq_true, true_and,
            Bool.false_eq_true, ↓reduceIte]
        · rw [hbv, hby] at ht; cases ht
    rw [h2]
    have h3 : ∀ v ∈ S, (∑ y ∈ S, if v ≠ y then 1 else 0) = S.card - 1 := by
      intro v hv
      have hfilt : S.filter (fun y => v ≠ y) = S.erase v := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
      rw [← Finset.card_filter, hfilt, Finset.card_erase_of_mem hv]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]
  have hv_ex : ∃ v ∈ S, 2 ≤ (outS v).card := by
    have hS4 : 4 ≤ S.card := hu
    by_contra hall
    push Not at hall
    have hle : ∑ v ∈ S, (outS v).card ≤ ∑ _v ∈ S, 1 :=
      Finset.sum_le_sum (fun v hv => Nat.le_of_lt_succ (hall v hv))
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hle
    have hge : S.card * 3 ≤ S.card * (S.card - 1) :=
      Nat.mul_le_mul_left S.card (by omega)
    omega
  rcases hv_ex with ⟨v, hvS, hv2⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < (outS v).card) with ⟨a, ha, b, hb, hab⟩
  have hv_mem := Finset.mem_filter.mp hvS
  have ha_mem := Finset.mem_filter.mp ha
  have hb_mem := Finset.mem_filter.mp hb
  have haS := Finset.mem_filter.mp ha_mem.1
  have hbS := Finset.mem_filter.mp hb_mem.1
  cases hba : beats a b
  · have hba' : beats b a = true := by
      have ht := htourn a b hab
      rw [hba] at ht
      cases h : beats b a
      · rw [h] at ht; cases ht
      · rfl
    exact ⟨u, v, b, a, hv_mem.2.1.symm, hbS.2.1.symm, haS.2.1.symm,
           hb_mem.2.1.symm, ha_mem.2.1.symm, hab.symm,
           hv_mem.2.2, hbS.2.2, haS.2.2, hb_mem.2.2, ha_mem.2.2, hba'⟩
  · exact ⟨u, v, a, b, hv_mem.2.1.symm, haS.2.1.symm, hbS.2.1.symm,
           ha_mem.2.1.symm, hb_mem.2.1.symm, hab,
           hv_mem.2.2, haS.2.2, hbS.2.2, ha_mem.2.2, hb_mem.2.2, hba⟩

/-- **Theorem 2.2 (`ES_T(4) ≤ 9` Upper Bound):**
No alternating triple system on `9` points avoids convex `4`-gons.
Proof: the link tournament `beats i j := χ 0 i.succ j.succ` on `Fin 8` contains a
transitive `4`-tournament `(u, v, w1, w2)`. Non-convexity of `{0, x, y, z}` forces
`χ x y z = false` on every transitive triple, making `bdySum χ u' v' w1' w2' = 0`. -/
theorem thm2_2_es_tier0_4_upper (χ : SignMap 9) (hχ : IsAlternating χ) :
    ¬ NoConvexKGonChirotope χ 4 := by
  intro hno4
  let beats : Fin 8 → Fin 8 → Bool := fun i j => χ 0 i.succ j.succ
  have htourn : ∀ i j : Fin 8, i ≠ j → beats i j = !beats j i := by
    intro i j hij
    have hne0i : (0 : Fin 9) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have hne0j : (0 : Fin 9) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hneij : i.succ ≠ j.succ := Fin.succ_injective _ |>.ne hij
    have h := hχ.2 0 j.succ i.succ ⟨hne0j, hne0i, hneij.symm⟩
    exact h
  rcases tournament8_has_tt4 beats htourn with
    ⟨u, v, w1, w2, huv, hu1, hu2, hv1, hv2, h12, hbuv, hbu1, hbu2, hbv1, hbv2, hb12⟩
  have htrans : ∀ x y z : Fin 8, x ≠ y → x ≠ z → y ≠ z →
      beats x y = true → beats y z = true → beats x z = true →
      χ x.succ y.succ z.succ = false := by
    intro x y z hxy hxz hyz h1 h2 h3
    have hne := bdySum_ne_zero_of_noConvex4 χ hχ hno4
      (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm (Fin.succ_ne_zero z).symm
      (Fin.succ_injective _ |>.ne hxy) (Fin.succ_injective _ |>.ne hxz)
      (Fin.succ_injective _ |>.ne hyz)
    simp only [bdySum, bsign] at hne
    change χ 0 x.succ y.succ = true at h1
    change χ 0 y.succ z.succ = true at h2
    change χ 0 x.succ z.succ = true at h3
    rw [h1, h2, h3] at hne
    cases hc : χ x.succ y.succ z.succ
    · rfl
    · rw [hc] at hne; exact absurd rfl hne
  have hc1 := htrans v w1 w2 hv1 hv2 h12 hbv1 hb12 hbv2
  have hc2 := htrans u w1 w2 hu1 hu2 h12 hbu1 hb12 hbu2
  have hc3 := htrans u v w2 huv hu2 hv2 hbuv hbv2 hbu2
  have hc4 := htrans u v w1 huv hu1 hv1 hbuv hbv1 hbu1
  have hne := bdySum_ne_zero_of_noConvex4 χ hχ hno4
    (Fin.succ_injective _ |>.ne huv) (Fin.succ_injective _ |>.ne hu1)
    (Fin.succ_injective _ |>.ne hu2) (Fin.succ_injective _ |>.ne hv1)
    (Fin.succ_injective _ |>.ne hv2) (Fin.succ_injective _ |>.ne h12)
  simp only [bdySum, bsign, hc1, hc2, hc3, hc4] at hne
  exact hne rfl

/-- Decode a `+`/`-` chirotope bitstring on `C(n, 3)` lexicographic triples into a `SignMap n`. -/
def tripleRank (n a b c : ℕ) : ℕ :=
  -- Number of triples (i, j, k) with i < j < k < n lexicographically preceding (a, b, c)
  let c3 (m : ℕ) : ℕ := m * (m - 1) * (m - 2) / 6
  let c2 (m : ℕ) : ℕ := m * (m - 1) / 2
  (c3 n - c3 (n - a)) + (c2 (n - 1 - a) - c2 (n - b)) + (c - b - 1)

def signMapOfBitArray (n : ℕ) (bits : Array Bool) : SignMap n :=
  altOfOrdered (fun a b c => bits.getD (tripleRank n a.val b.val c.val) false)

/-- Explicit 56-bit `PSL(2, 7)` 8-point alternating triple system avoiding all convex `4`-gons. -/
def tier0Witness8Bits : Array Bool :=
  #[true, true, true, false, false, false, true, false,
    true, true, false, true, true, false, true, false,
    true, true, true, false, true, false, true, true,
    false, false, false, false, false, true, false, true,
    false, false, true, false, true, false, true, false,
    true, true, false, false, false, true, true, false,
    false, true, true, true, true, false, false, false]

def tier0Witness8 : SignMap 8 := signMapOfBitArray 8 tier0Witness8Bits

/-- Helper: extract 4 strictly ordered elements from a 4-element `Finset (Fin n)`. -/
lemma finset_card4_exists_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 4) :
    ∃ a b c d : Fin n, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a < b ∧ b < c ∧ c < d := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h1
  have ha : a ∈ S := Finset.min'_mem S h1
  have h2 : (S.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, hS]; omega)
  let b := (S.erase a).min' h2
  have hb_e : b ∈ S.erase a := Finset.min'_mem _ h2
  have hb : b ∈ S := Finset.mem_of_mem_erase hb_e
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) (Finset.ne_of_mem_erase hb_e).symm
  have h3 : ((S.erase a).erase b).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb_e, Finset.card_erase_of_mem ha, hS]; omega)
  let c := ((S.erase a).erase b).min' h3
  have hc_e : c ∈ (S.erase a).erase b := Finset.min'_mem _ h3
  have hc_a : c ∈ S.erase a := Finset.mem_of_mem_erase hc_e
  have hc : c ∈ S := Finset.mem_of_mem_erase hc_a
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le _ c hc_a) (Finset.ne_of_mem_erase hc_e).symm
  have h4 : (((S.erase a).erase b).erase c).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hc_e, Finset.card_erase_of_mem hb_e,
          Finset.card_erase_of_mem ha, hS]; omega)
  let d := (((S.erase a).erase b).erase c).min' h4
  have hd_e : d ∈ ((S.erase a).erase b).erase c := Finset.min'_mem _ h4
  have hd_b : d ∈ (S.erase a).erase b := Finset.mem_of_mem_erase hd_e
  have hd : d ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_b)
  have hcd : c < d := lt_of_le_of_ne (Finset.min'_le _ d hd_b) (Finset.ne_of_mem_erase hd_e).symm
  exact ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩

/-- **Theorem 2.2 (`ES_T(4) = 9` Lower Witness):**
Explicit 8-point alternating triple system with zero convex `4`-gons. -/
theorem thm2_2_es_tier0_4_lower :
    IsAlternating tier0Witness8 ∧ NoConvexKGonChirotope tier0Witness8 4 := by
  refine ⟨altOfOrdered_isAlternating _, ?_⟩
  have hdec : (List.finRange 8).all (fun a =>
      ((List.finRange 8).drop (a.val + 1)).all (fun b =>
      ((List.finRange 8).drop (b.val + 1)).all (fun c =>
      ((List.finRange 8).drop (c.val + 1)).all (fun d =>
        !isConvexCyc4 (cyc4Pattern tier0Witness8 a b c d))))) = true := by
    decide +kernel
  intro S ⟨hcard, hconv⟩
  rcases finset_card4_exists_lt hcard with ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩
  simp only [List.all_eq_true, List.mem_finRange, mem_drop_finRange_iff, true_implies] at hdec
  have h1 := hdec a b hab c hbc d hcd
  have hc1 := hconv a ha b hb c hc d hd hab hbc hcd
  simp [hc1] at h1

/-! ### 5. Theorem 2.3: Explicit `geo4`-Only `5`-Gon-Free Certificates (`ES_{geo4}(5) ≥ 11`) -/

/-- Explicit 84-bit `n = 9` `geo4`-valid certificate with `0` convex `5`-gons (`50` convex `4`-sets). -/
def geo4Witness9Bits : Array Bool :=
  #[true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, true, true,
    true, true, true, false, false, false, false, false, true, true,
    false, false, false, true, false, false, true, true, true, true,
    false, false, true, false]

/-- Explicit 120-bit `n = 10` `geo4`-valid certificate with `0` convex `5`-gons (`82` convex `4`-sets). -/
def geo4Witness10Bits : Array Bool :=
  #[true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false,
    true, true, false, false, false, false, false, true, false, true,
    false, false, true, true, true, true, false, true, true, false,
    false, false, false, true, false, true, false, true, true, true]

def geo4Witness9 : SignMap 9 := signMapOfBitArray 9 geo4Witness9Bits
def geo4Witness10 : SignMap 10 := signMapOfBitArray 10 geo4Witness10Bits

/-- Helper: extract 5 strictly ordered elements from a 5-element `Finset (Fin n)`. -/
lemma finset_card5_exists_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 5) :
    ∃ a b c d e : Fin n, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ e ∈ S ∧
      a < b ∧ b < c ∧ c < d ∧ d < e := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h1
  have ha : a ∈ S := Finset.min'_mem S h1
  have hS1 : (S.erase a).card = 4 := by rw [Finset.card_erase_of_mem ha, hS]
  rcases finset_card4_exists_lt hS1 with ⟨b, c, d, e, hb, hc, hd, he, hbc, hcd, hde⟩
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_of_mem_erase hb))
    (Finset.ne_of_mem_erase hb).symm
  exact ⟨a, b, c, d, e, ha, Finset.mem_of_mem_erase hb, Finset.mem_of_mem_erase hc,
         Finset.mem_of_mem_erase hd, Finset.mem_of_mem_erase he, hab, hbc, hcd, hde⟩

/-- Decidable check for `NoConvexKGonChirotope χ 5` on `Fin n` (ordered `C(n, 5)` enumeration). -/
def checkNoConvex5 (n : ℕ) (χ : SignMap n) : Bool :=
  (List.finRange n).all fun a =>
  ((List.finRange n).drop (a.val + 1)).all fun b =>
  ((List.finRange n).drop (b.val + 1)).all fun c =>
  ((List.finRange n).drop (c.val + 1)).all fun d =>
  ((List.finRange n).drop (d.val + 1)).all fun e =>
    !(isConvexCyc4 (cyc4Pattern χ a b c d) &&
      isConvexCyc4 (cyc4Pattern χ a b c e) &&
      isConvexCyc4 (cyc4Pattern χ a b d e) &&
      isConvexCyc4 (cyc4Pattern χ a c d e) &&
      isConvexCyc4 (cyc4Pattern χ b c d e))

/-- Count of convex `4`-subsets in `χ : SignMap n` (ordered `C(n, 4)` enumeration). -/
def countConvex4Sets (n : ℕ) (χ : SignMap n) : ℕ :=
  ((List.finRange n).flatMap fun a =>
   ((List.finRange n).drop (a.val + 1)).flatMap fun b =>
   ((List.finRange n).drop (b.val + 1)).flatMap fun c =>
   ((List.finRange n).drop (c.val + 1)).filterMap fun d =>
     if isConvexCyc4 (cyc4Pattern χ a b c d) then some () else none).length

lemma satisfiesGeo4_of_check {n : ℕ} (χ : SignMap n) (h : checkGeo4 n χ = true) :
    SatisfiesGeo4 χ := by
  intro a b c d hab hbc hcd
  simp only [checkGeo4, List.all_eq_true, List.mem_finRange, mem_drop_finRange_iff, true_implies] at h
  have h1 := h a b hab c hbc d hcd
  simpa using h1

lemma noConvex5_of_check {n : ℕ} (χ : SignMap n) (h : checkNoConvex5 n χ = true) :
    NoConvexKGonChirotope χ 5 := by
  intro S ⟨hcard, hconv⟩
  rcases finset_card5_exists_lt hcard with ⟨a, b, c, d, e, ha, hb, hc, hd, he, hab, hbc, hcd, hde⟩
  simp only [checkNoConvex5, List.all_eq_true, List.mem_finRange, mem_drop_finRange_iff, true_implies] at h
  have h1 := h a b hab c hbc d hcd e hde
  have hc1 := hconv a ha b hb c hc d hd hab hbc hcd
  have hc2 := hconv a ha b hb c hc e he hab hbc (lt_trans hcd hde)
  have hc3 := hconv a ha b hb d hd e he hab (lt_trans hbc hcd) hde
  have hc4 := hconv a ha c hc d hd e he (lt_trans hab hbc) hcd hde
  have hc5 := hconv b hb c hc d hd e he hbc hcd hde
  simp [hc1, hc2, hc3, hc4, hc5] at h1

/-- **Theorem 2.3 (`ES_{geo4}(5) ≥ 11 > 9`):**
Both the 9-point (84-bit, `50` convex 4-sets) and 10-point (120-bit, `82` convex 4-sets)
explicit certificates satisfy `IsAlternating`, `SatisfiesGeo4`, and avoid all convex
`5`-gons — proving `ES_{geo4}(5) ≥ 11` and establishing that `AX5` is strictly necessary
for `ES(5) = 9`. -/
theorem thm2_3_es_geo4_5_ge_11 :
    IsAlternating geo4Witness9 ∧ SatisfiesGeo4 geo4Witness9 ∧
      NoConvexKGonChirotope geo4Witness9 5 ∧ countConvex4Sets 9 geo4Witness9 = 50 ∧
    IsAlternating geo4Witness10 ∧ SatisfiesGeo4 geo4Witness10 ∧
      NoConvexKGonChirotope geo4Witness10 5 ∧ countConvex4Sets 10 geo4Witness10 = 82 := by
  have hg9 : checkGeo4 9 geo4Witness9 = true := by decide +kernel
  have hn9 : checkNoConvex5 9 geo4Witness9 = true := by decide +kernel
  have hc9 : countConvex4Sets 9 geo4Witness9 = 50 := by decide +kernel
  have hg10 : checkGeo4 10 geo4Witness10 = true := by decide +kernel
  have hn10 : checkNoConvex5 10 geo4Witness10 = true := by decide +kernel
  have hc10 : countConvex4Sets 10 geo4Witness10 = 82 := by decide +kernel
  exact ⟨altOfOrdered_isAlternating _, satisfiesGeo4_of_check _ hg9,
         noConvex5_of_check _ hn9, hc9,
         altOfOrdered_isAlternating _, satisfiesGeo4_of_check _ hg10,
         noConvex5_of_check _ hn10, hc10⟩

end ErdosSzekeres33
