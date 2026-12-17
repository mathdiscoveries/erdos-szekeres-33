module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33
public import Solution

/-!
# Hypothesis-Satisfiability & Definition Sanity Witnesses (`ErdosSzekeres33.Sanity`)

Verifies hypothesis-satisfiability and definition sanity for the definitions and
binder-bearing compared theorems in `Challenge.lean` / `Solution.lean` (`0 sorry`,
`0 native_decide`, standard axioms only):

1. Affirmative and negative definition checks for `NoThreeCollinear`, `InConvexPosition`,
   `IsCup`, `IsCap`, `ValidLayerSignature`, `IsAlternating`, `SatisfiesGeo4`, and
   `SatisfiesAX5Full`.
2. Concrete hypothesis-satisfiability witnesses for every satisfiable binder-bearing
   compared theorem:
   - `convexLayerSizes_valid` at `n = 32, k = 7` (from `prong3_cup_cap_and_etv_bounds`;
     note `thm1_1_layer_bounds` assumes a putative `33`-point `7`-gon-free set, whose
     nonexistence is the open conjecture `ES(7) = 33`),
   - `thm1_2_supporting_chord` (`5`-point set with `3` outer and `2` interior points, `k = 6`),
   - `thm1_2_far_chain_visibility` (`6`-point set with nested triangles, `m = 3, w = 1, k = 7`),
   - `cor1_3_w5_ax5_forces_7gon` (all-positive `w5Completion 63`),
   - `thm1_4_strong_valtr_clusters` (`m = 3` clusters of sizes `1, 2, 2` in adapted Valtr frames),
   - `thm2_1_reduced_ax5_equiv_full`, `thm2_2_es_geo4_4_le_5`, `thm2_2_es_ax5_4_le_5`.
-/

@[expose] public section

namespace ErdosSzekeres33Sanity

open ErdosSzekeres33Challenge

/-! ### 1. Affirmative and Negative Definition Checks -/

theorem sanity_noThreeCollinear_pos :
    NoThreeCollinear ({(0, 0), (1, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
  intro p hp q hq r hr hpq hpr hqr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl
  all_goals first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr |
    (unfold orient2d; norm_num)

theorem sanity_noThreeCollinear_neg :
    ¬ NoThreeCollinear ({(0, 0), (1, 0), (2, 0)} : Finset (ℝ × ℝ)) := by
  intro h
  have h0 := h (0, 0) (by simp) (1, 0) (by simp) (2, 0) (by simp)
    (by norm_num) (by norm_num) (by norm_num)
  simp [orient2d] at h0

theorem sanity_isCup_pos_and_not_cap :
    IsCup [(0, 0), (1, 0), (2, 1)] ∧ ¬ IsCap [(0, 0), (1, 0), (2, 1)] := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this; simp [orient2d]
  · intro hcap
    have h0 := hcap.2 0 (by simp)
    simp [orient2d] at h0
    norm_num at h0

theorem sanity_inConvexPosition_neg :
    ¬ InConvexPosition ({(0, 0), (3, 0), (0, 3), (1, 1)} : Finset (ℝ × ℝ)) := by
  intro hconv
  apply hconv (1, 1) (by simp)
  rw [ErdosSzekeres33.mem_convexHull_finset_iff]
  refine ⟨fun _ => (1 : ℝ) / 3, fun _ _ => by norm_num, ?_, ?_⟩
  · have hE : ({(0, 0), (3, 0), (0, 3), (1, 1)} : Finset (ℝ × ℝ)).erase (1, 1) =
        {(0, 0), (3, 0), (0, 3)} := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
      · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, by simp⟩
    rw [hE]
    have h1 : ((0 : ℝ), (0 : ℝ)) ∉ ({(3, 0), (0, 3)} : Finset (ℝ × ℝ)) := by norm_num
    have h2 : ((3 : ℝ), (0 : ℝ)) ∉ ({(0, 3)} : Finset (ℝ × ℝ)) := by norm_num
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    norm_num
  · have hE : ({(0, 0), (3, 0), (0, 3), (1, 1)} : Finset (ℝ × ℝ)).erase (1, 1) =
        {(0, 0), (3, 0), (0, 3)} := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
      · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, by simp⟩
    rw [hE]
    have h1 : ((0 : ℝ), (0 : ℝ)) ∉ ({(3, 0), (0, 3)} : Finset (ℝ × ℝ)) := by norm_num
    have h2 : ((3 : ℝ), (0 : ℝ)) ∉ ({(0, 3)} : Finset (ℝ × ℝ)) := by norm_num
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    ext <;> simp

theorem sanity_validLayerSignature_pos_and_neg :
    ValidLayerSignature 33 7 [6, 6, 6, 6, 6, 3] ∧
    ¬ ValidLayerSignature 33 7 [7, 6, 6, 6, 5, 3] := by
  constructor
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro _; norm_num
  · intro h
    have h0 := h.2.2.1 0 (by decide)
    simp at h0

/-! ### 2. Concrete Hypothesis Witnesses for Binder-Bearing Compared Theorems -/

/-- `n = 32, k = 7` planar witness for `convexLayerSizes_valid` (from `prong3_cup_cap_and_etv_bounds`). -/
theorem sanity_convexLayerSizes_32 :
    ∃ P : Finset (ℝ × ℝ), P.card = 32 ∧ NoThreeCollinear P ∧ NoConvexKGon P 7 ∧
      ValidLayerSignature 32 7 (convexLayerSizes P) := by
  rcases prong3_cup_cap_and_etv_bounds.2.2.2.2.2 with ⟨P, hcard, _, hgp, hno7⟩
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hv := ErdosSzekeres33.convexLayerSizes_valid hne hgp hno7 (by omega)
  rw [hcard] at hv
  have heq : convexLayerSizes P = ErdosSzekeres33.convexLayerSizes P := by
    -- Direct equality via fuel induction
    have hfuel : ∀ (fuel : ℕ) (Q : Finset (ℝ × ℝ)), Q.card ≤ fuel →
        convexLayerSizesFuel fuel Q = ErdosSzekeres33.convexLayerSizes Q := by
      intro fuel; induction fuel with
      | zero =>
        intro Q hQ; have : Q = ∅ := Finset.card_eq_zero.mp (by omega)
        subst this; unfold convexLayerSizesFuel ErdosSzekeres33.convexLayerSizes; simp
      | succ k ih =>
        intro Q hQ; unfold convexLayerSizesFuel ErdosSzekeres33.convexLayerSizes
        by_cases hq : Q.Nonempty
        · simp only [hq, ↓reduceIte, ↓reduceDIte]
          have hsub := ErdosSzekeres33.outerLayer_subset Q
          have hpos := Finset.card_pos.mpr (ErdosSzekeres33.outerLayer_nonempty hq)
          have hlt : (Q \ ErdosSzekeres33.outerLayer Q).card < Q.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
            have := Finset.card_le_card hsub; omega
          congr 1; exact ih (Q \ ErdosSzekeres33.outerLayer Q) (by omega)
        · simp only [hq, ↓reduceIte, ↓reduceDIte]
    exact hfuel P.card P le_rfl
  exact ⟨P, hcard, hgp, hno7, heq ▸ hv⟩

/-- Hypothesis-satisfiability witness for `cor1_3_w5_ax5_forces_7gon` (`w5Completion 63` = constant `+`). -/
theorem sanity_cor1_3_hypotheses :
    ∃ χ : SignMap 7, IsAlternating χ ∧ SatisfiesAX5Full χ ∧ SatisfiesDumitruW5Fixed χ := by
  let χ : SignMap 7 := altOfOrdered (fun _ _ _ => true)
  have halt : IsAlternating χ := ErdosSzekeres33.altOfOrdered_isAlternating _
  have hax5 : SatisfiesAX5Full χ := by
    rw [← thm2_1_reduced_ax5_equiv_full χ halt]
    have hdec : ErdosSzekeres33.checkAX5Reduced 7 χ = true := by decide +kernel
    intro p1 p2 p3 p4 p5 hd h34 h35 hp1 hp2 hp3 hp4 hp5
    rcases hd with ⟨h12, h13, h14, h15, h23, h24, h25, _, _, h45⟩
    simp only [ErdosSzekeres33.checkAX5Reduced, List.all_eq_true, List.mem_finRange,
      true_implies] at hdec
    have hc := hdec p1 p2
    simp only [beq_iff_eq, h12, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hc
    have hc := hc p3
    simp only [Bool.or_eq_true, beq_iff_eq, h13.symm, h23.symm, or_self, ↓reduceIte,
      List.all_eq_true, ErdosSzekeres33.mem_drop_finRange_iff] at hc
    have hc := hc p4 h34
    simp only [h14.symm, h24.symm, or_self, ↓reduceIte,
      List.all_eq_true, ErdosSzekeres33.mem_drop_finRange_iff] at hc
    have hc := hc p5 h35
    simp only [h15.symm, h25.symm, h45.symm, or_self, ↓reduceIte,
      hp1, hp2, hp3, hp4, hp5, Bool.and_self, Bool.not_true, Bool.false_or] at hc
    exact hc
  refine ⟨χ, halt, hax5, ?_, ?_, ?_⟩
  · intro u v w _ huv hvw; simp [χ, altOfOrdered, huv, hvw]
  · intro x hx; simp [χ, altOfOrdered, show (0 : Fin 7) < 1 by decide,
      Fin.lt_def.mpr (by simp; omega : (1 : Fin 7).val < x.val)]
  · intro x hx1 hx2; simp [χ, altOfOrdered,
      Fin.lt_def.mpr (by simp; omega : (0 : Fin 7).val < x.val),
      Fin.lt_def.mpr (by simp; omega : x.val < (6 : Fin 7).val)]

/-- Hypothesis-satisfiability witness for `thm2_1_reduced_ax5_equiv_full`, `thm2_2_es_geo4_4_le_5`, and
`thm2_2_es_ax5_4_le_5` (all-positive alternating system on `Fin 5`). -/
theorem sanity_n5_cc_witness :
    ∃ χ : SignMap 5, IsAlternating χ ∧ SatisfiesGeo4 χ ∧ SatisfiesAX5Full χ := by
  let χ : SignMap 5 := altOfOrdered (fun _ _ _ => true)
  have halt : IsAlternating χ := ErdosSzekeres33.altOfOrdered_isAlternating _
  have hg4 : SatisfiesGeo4 χ :=
    ErdosSzekeres33.satisfiesGeo4_of_check χ (by decide +kernel)
  have hax5 : SatisfiesAX5Full χ := by
    rw [← thm2_1_reduced_ax5_equiv_full χ halt]
    have hdec : ErdosSzekeres33.checkAX5Reduced 5 χ = true := by decide +kernel
    intro p1 p2 p3 p4 p5 hd h34 h35 hp1 hp2 hp3 hp4 hp5
    rcases hd with ⟨h12, h13, h14, h15, h23, h24, h25, _, _, h45⟩
    simp only [ErdosSzekeres33.checkAX5Reduced, List.all_eq_true, List.mem_finRange,
      true_implies] at hdec
    have hc := hdec p1 p2
    simp only [beq_iff_eq, h12, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hc
    have hc := hc p3
    simp only [Bool.or_eq_true, beq_iff_eq, h13.symm, h23.symm, or_self, ↓reduceIte,
      List.all_eq_true, ErdosSzekeres33.mem_drop_finRange_iff] at hc
    have hc := hc p4 h34
    simp only [h14.symm, h24.symm, or_self, ↓reduceIte,
      List.all_eq_true, ErdosSzekeres33.mem_drop_finRange_iff] at hc
    have hc := hc p5 h35
    simp only [h15.symm, h25.symm, h45.symm, or_self, ↓reduceIte,
      hp1, hp2, hp3, hp4, hp5, Bool.and_self, Bool.not_true, Bool.false_or] at hc
    exact hc
  exact ⟨χ, halt, hg4, hax5⟩

/-- Hypothesis-satisfiability witness for `thm1_2_supporting_chord`: outer triangle `{(0,0), (10,0), (0,10)}`
plus two interior points `(2, 2)` and `(3, 1)` (`k = 6`). -/
theorem sanity_thm1_2_supporting_chord_hypotheses :
    let P : Finset (ℝ × ℝ) := {(0, 0), (10, 0), (0, 10), (2, 2), (3, 1)}
    NoThreeCollinear P ∧ NoConvexKGon P 6 ∧
    ((2 : ℝ), 2) ∈ P \ outerLayer P ∧ ((3 : ℝ), 1) ∈ P \ outerLayer P ∧
    ((2 : ℝ), (2 : ℝ)) ≠ ((3 : ℝ), (1 : ℝ)) := by
  classical
  intro P
  have hgp : NoThreeCollinear P := by
    intro p hp q hq r hr hpq hpr hqr
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr |
      (unfold orient2d; norm_num)
  have hcard : P.card ≤ 5 := by
    calc P.card ≤ ({(10, 0), (0, 10), (2, 2), (3, 1)} : Finset (ℝ × ℝ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({(0, 10), (2, 2), (3, 1)} : Finset (ℝ × ℝ)).card + 1 + 1 := by linarith [Finset.card_insert_le ((10 : ℝ), 0) ({(0, 10), (2, 2), (3, 1)} : Finset (ℝ × ℝ))]
      _ ≤ ({(2, 2), (3, 1)} : Finset (ℝ × ℝ)).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le ((0 : ℝ), 10) ({(2, 2), (3, 1)} : Finset (ℝ × ℝ))]
      _ ≤ ({(3, 1)} : Finset (ℝ × ℝ)).card + 1 + 1 + 1 + 1 := by linarith [Finset.card_insert_le ((2 : ℝ), 2) ({(3, 1)} : Finset (ℝ × ℝ))]
      _ = 5 := by simp
  have hno6 : NoConvexKGon P 6 := by
    intro S hSP hSc _
    have := Finset.card_le_card hSP
    omega
  have h_in_tri : ∀ (x : ℝ × ℝ) (a b c : ℝ),
      0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a * 0 + b * 10 + c * 0 = x.1 → a * 0 + b * 0 + c * 10 = x.2 →
      x ∈ P → x ≠ (0, 0) → x ≠ (10, 0) → x ≠ (0, 10) →
      x ∈ P \ outerLayer P := by
    intro x a b c ha hb hc hsum hx1 hx2 hxP hx0 hx10 hx01
    rw [Finset.mem_sdiff]
    refine ⟨hxP, ?_⟩
    unfold outerLayer
    simp only [Finset.mem_filter, not_and, not_not]
    intro _
    have hsub : ({(0, 0), (10, 0), (0, 10)} : Finset (ℝ × ℝ)) ⊆ P.erase x := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_erase]
      rcases hy with rfl | rfl | rfl
      · exact ⟨hx0.symm, by simp [P]⟩
      · exact ⟨hx10.symm, by simp [P]⟩
      · exact ⟨hx01.symm, by simp [P]⟩
    apply convexHull_mono (by exact_mod_cast hsub)
    rw [ErdosSzekeres33.mem_convexHull_finset_iff]
    refine ⟨fun y => if y = (0, 0) then a else if y = (10, 0) then b else c, ?_, ?_, ?_⟩
    · intro y _; dsimp only; split_ifs <;> assumption
    · have h1 : ((0 : ℝ), 0) ∉ ({(10, 0), (0, 10)} : Finset (ℝ × ℝ)) := by norm_num
      have h2 : ((10 : ℝ), 0) ∉ ({(0, 10)} : Finset (ℝ × ℝ)) := by norm_num
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      simp [← add_assoc, hsum]
    · have h1 : ((0 : ℝ), 0) ∉ ({(10, 0), (0, 10)} : Finset (ℝ × ℝ)) := by norm_num
      have h2 : ((10 : ℝ), 0) ∉ ({(0, 10)} : Finset (ℝ × ℝ)) := by norm_num
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      ext <;> simp <;> linarith
  refine ⟨hgp, hno6, ?_, ?_, by norm_num⟩
  · exact h_in_tri (2, 2) (3 / 5) (1 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp [P]) (by norm_num) (by norm_num) (by norm_num)
  · exact h_in_tri (3, 1) (3 / 5) (3 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp [P]) (by norm_num) (by norm_num) (by norm_num)

/-- Hypothesis-satisfiability witness for `thm1_2_far_chain_visibility`: outer triangle `{(0,0), (20,0), (0,20)}`
with inner CCW triangle `b = [(3, 3), (7, 3), (4, 7)]` (`m = 3, w = 1, k = 7`). -/
theorem sanity_thm1_2_far_chain_hypotheses :
    let P : Finset (ℝ × ℝ) := {(0, 0), (20, 0), (0, 20), (3, 3), (7, 3), (4, 7)}
    let b : Fin 3 → ℝ × ℝ := fun t => match t.val with | 0 => (3, 3) | 1 => (7, 3) | _ => (4, 7)
    NoThreeCollinear P ∧ NoConvexKGon P 7 ∧ Function.Injective b ∧
    (∀ t : Fin 3, b t ∈ P \ outerLayer P) ∧
    (∀ (t : Fin 3) (hnext : t.val + 1 < 3) (s : Fin 3),
      s ≠ t → s ≠ ⟨t.val + 1, hnext⟩ →
      0 < orient2d (b t) (b ⟨t.val + 1, hnext⟩) (b s)) := by
  classical
  intro P b
  have hgp : NoThreeCollinear P := by
    intro p hp q hq r hr hpq hpr hqr
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr |
      (unfold orient2d; norm_num)
  have hcard : P.card ≤ 6 := by
    calc P.card ≤ ({(20, 0), (0, 20), (3, 3), (7, 3), (4, 7)} : Finset (ℝ × ℝ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({(0, 20), (3, 3), (7, 3), (4, 7)} : Finset (ℝ × ℝ)).card + 1 + 1 := by linarith [Finset.card_insert_le ((20 : ℝ), 0) ({(0, 20), (3, 3), (7, 3), (4, 7)} : Finset (ℝ × ℝ))]
      _ ≤ ({(3, 3), (7, 3), (4, 7)} : Finset (ℝ × ℝ)).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le ((0 : ℝ), 20) ({(3, 3), (7, 3), (4, 7)} : Finset (ℝ × ℝ))]
      _ ≤ ({(7, 3), (4, 7)} : Finset (ℝ × ℝ)).card + 1 + 1 + 1 + 1 := by linarith [Finset.card_insert_le ((3 : ℝ), 3) ({(7, 3), (4, 7)} : Finset (ℝ × ℝ))]
      _ ≤ ({(4, 7)} : Finset (ℝ × ℝ)).card + 1 + 1 + 1 + 1 + 1 := by linarith [Finset.card_insert_le ((7 : ℝ), 3) ({(4, 7)} : Finset (ℝ × ℝ))]
      _ = 6 := by simp
  have hno7 : NoConvexKGon P 7 := by
    intro S hSP hSc _
    have := Finset.card_le_card hSP
    omega
  have hinj : Function.Injective b := by
    intro s t hst
    fin_cases s <;> fin_cases t <;> simp [b] at hst ⊢
  have h_in_tri : ∀ (x : ℝ × ℝ) (u v w : ℝ),
      0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
      u * 0 + v * 20 + w * 0 = x.1 → u * 0 + v * 0 + w * 20 = x.2 →
      x ∈ P → x ≠ (0, 0) → x ≠ (20, 0) → x ≠ (0, 20) →
      x ∈ P \ outerLayer P := by
    intro x u v w hu hv hw hsum hx1 hx2 hxP hx0 hx20 hx02
    rw [Finset.mem_sdiff]
    refine ⟨hxP, ?_⟩
    unfold outerLayer
    simp only [Finset.mem_filter, not_and, not_not]
    intro _
    have hsub : ({(0, 0), (20, 0), (0, 20)} : Finset (ℝ × ℝ)) ⊆ P.erase x := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_erase]
      rcases hy with rfl | rfl | rfl
      · exact ⟨hx0.symm, by simp [P]⟩
      · exact ⟨hx20.symm, by simp [P]⟩
      · exact ⟨hx02.symm, by simp [P]⟩
    apply convexHull_mono (by exact_mod_cast hsub)
    rw [ErdosSzekeres33.mem_convexHull_finset_iff]
    refine ⟨fun y => if y = (0, 0) then u else if y = (20, 0) then v else w, ?_, ?_, ?_⟩
    · intro y _; dsimp only; split_ifs <;> assumption
    · have h1 : ((0 : ℝ), 0) ∉ ({(20, 0), (0, 20)} : Finset (ℝ × ℝ)) := by norm_num
      have h2 : ((20 : ℝ), 0) ∉ ({(0, 20)} : Finset (ℝ × ℝ)) := by norm_num
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      simp [← add_assoc, hsum]
    · have h1 : ((0 : ℝ), 0) ∉ ({(20, 0), (0, 20)} : Finset (ℝ × ℝ)) := by norm_num
      have h2 : ((20 : ℝ), 0) ∉ ({(0, 20)} : Finset (ℝ × ℝ)) := by norm_num
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      ext <;> simp <;> linarith
  refine ⟨hgp, hno7, hinj, ?_, ?_⟩
  · intro t; fin_cases t
    · exact h_in_tri (3, 3) (7 / 10) (3 / 20) (3 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by simp [P]) (by norm_num) (by norm_num) (by norm_num)
    · exact h_in_tri (7, 3) (1 / 2) (7 / 20) (3 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by simp [P]) (by norm_num) (by norm_num) (by norm_num)
    · exact h_in_tri (4, 7) (9 / 20) (1 / 5) (7 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by simp [P]) (by norm_num) (by norm_num) (by norm_num)
  · intro t hnext s hst hst1
    fin_cases t <;> fin_cases s <;> simp [b] at hnext hst hst1 ⊢
    all_goals simp [orient2d]; norm_num

/-- Hypothesis-satisfiability witness for `thm1_4_strong_valtr_clusters` (`m = 3`, one singleton + two pairs,
total `5` points). -/
theorem sanity_thm1_4_hypotheses :
    ∃ (A : Fin 3 → Finset (ℝ × ℝ)),
      Pairwise (fun s t => Disjoint (A s) (A t)) ∧
      (∀ t : Fin 3, (A t).Nonempty) ∧
      NoConvexKGon (Finset.univ.biUnion A) 7 ∧
      (∀ t : Fin 3, 2 ≤ (A t).card →
        ValtrClusterInFrame (A t) ((Finset.univ.erase t).biUnion A)) ∧
      (∀ (C : Fin 3 → List (ℝ × ℝ)),
        (∀ t : Fin 3, (C t).length ≥ 1 ∧ IsOutwardChain (A t) (C t)) →
        (∑ t : Fin 3, (C t).length) ≤ 6) ∧
      (∃ t0 : Fin 3, (A t0).card = 1 ∧ ∀ t : Fin 3, t ≠ t0 → 2 ≤ (A t).card) := by
  -- A 0 = {(0, -10)} (singleton); A 1 = {(-1, 10), (1, 10)}; A 2 = {(-2, 20), (2, 20)}?
  -- Wait: for A 1 against K_1 = A 0 ∪ A 2, K_1 must lie strictly below line(A 1)!
  -- Line through (-1, 10) and (1, 10) has y = 10; points of K_1 need y < 10!
  -- To make BOTH A 1 and A 2 satisfy y > 0 with the other clusters below their connecting line:
  -- Take A 0 = {(0, 1)}, A 1 = {(-3, 5), (-2, 6)} (line y = x + 8: at (0,1): 1 < 8; at (3,5): 5 < 11; at (2,6): 6 < 10!),
  -- A 2 = {(2, 6), (3, 5)} (line y = -x + 8: at (0,1): 1 < 8; at (-3,5): 5 < 11; at (-2,6): 6 < 10!).
  -- Check centralProj x = p.1/p.2:
  -- A 1: -3/5 < -2/6 = -1/3, orient2d (-3,5) (-2,6) z = (1)(z.2 - 5) - (1)(z.1 + 3) = z.2 - z.1 - 8 < 0 for z ∈ {(0,1),(2,6),(3,5)}!
  -- A 2: 2/6 = 1/3 < 3/5, orient2d (2,6) (3,5) z = (1)(z.2 - 6) - (-1)(z.1 - 2) = z.2 + z.1 - 8 < 0 for z ∈ {(0,1),(-3,5),(-2,6)}!
  -- Check non-collinearity of all 5 points {(0,1), (-3,5), (-2,6), (2,6), (3,5)}!
  -- Wait: (-2,6), (2,6), (-3,5), (3,5) have distinct pairwise slopes (0, 1, -1, 1/5, -1/5, etc.) and (0,1) is not on any!
  let A : Fin 3 → Finset (ℝ × ℝ) := fun t =>
    match t.val with
    | 0 => {(0, 1)}
    | 1 => {(-3, 5), (-2, 6)}
    | _ => {(2, 6), (3, 5)}
  have hU_eq : Finset.univ.biUnion A = ({(0, 1), (-3, 5), (-2, 6), (2, 6), (3, 5)} : Finset (ℝ × ℝ)) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.val_zero, Fin.val_succ, A, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hgp_all : NoThreeCollinear ({(0, 1), (-3, 5), (-2, 6), (2, 6), (3, 5)} : Finset (ℝ × ℝ)) := by
    intro p hp q hq r hr hpq hpr hqr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr |
      (unfold orient2d; norm_num)
  have hcard1 : (A 1).card = 2 := by
    simp only [A, Fin.val_one]
    exact Finset.card_pair (by norm_num)
  have hcard2 : (A 2).card = 2 := by
    simp only [A, Fin.val_two]
    exact Finset.card_pair (by norm_num)
  have hcard0 : (A 0).card = 1 := by simp [A]
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ⟨0, hcard0, ?_⟩⟩
  · intro s t hst
    fin_cases s <;> fin_cases t
    all_goals first | exact absurd rfl hst |
      (simp only [A, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]; norm_num)
  · intro t; fin_cases t <;> simp [A]
  · intro S hSU hSc _
    rw [hU_eq] at hSU
    have hle5 : ({(0, 1), (-3, 5), (-2, 6), (2, 6), (3, 5)} : Finset (ℝ × ℝ)).card ≤ 5 := by
      calc ({(0, 1), (-3, 5), (-2, 6), (2, 6), (3, 5)} : Finset (ℝ × ℝ)).card
          ≤ ({(-3, 5), (-2, 6), (2, 6), (3, 5)} : Finset (ℝ × ℝ)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({(-2, 6), (2, 6), (3, 5)} : Finset (ℝ × ℝ)).card + 1 + 1 := by linarith [Finset.card_insert_le ((-3 : ℝ), 5) ({(-2, 6), (2, 6), (3, 5)} : Finset (ℝ × ℝ))]
        _ ≤ ({(2, 6), (3, 5)} : Finset (ℝ × ℝ)).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le ((-2 : ℝ), 6) ({(2, 6), (3, 5)} : Finset (ℝ × ℝ))]
        _ ≤ ({(3, 5)} : Finset (ℝ × ℝ)).card + 1 + 1 + 1 + 1 := by linarith [Finset.card_insert_le ((2 : ℝ), 6) ({(3, 5)} : Finset (ℝ × ℝ))]
        _ = 5 := by simp
    have := Finset.card_le_card hSU
    omega
  · intro t ht
    have hunion_eq : A t ∪ (Finset.univ.erase t).biUnion A = Finset.univ.biUnion A := by
      ext p
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and]
      constructor
      · rintro (h | ⟨s, _, hs⟩); exact ⟨t, h⟩; exact ⟨s, hs⟩
      · rintro ⟨s, hs⟩; by_cases hst : s = t; subst hst; exact Or.inl hs; exact Or.inr ⟨s, hst, hs⟩
    fin_cases t
    · change 2 ≤ (A 0).card at ht; rw [hcard0] at ht; omega
    · refine ⟨by simp [A], ?_, ?_, ?_, ?_⟩
      · intro p hp; simp [A] at hp; rcases hp with rfl | rfl <;> norm_num
      · rw [hunion_eq, hU_eq]; exact hgp_all
      · intro p hp q hq hpq
        simp [A] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        all_goals first | exact absurd rfl hpq | (simp [orient2d]; norm_num)
      · intro p hp q hq hlt z hz
        simp [A] at hp hq
        have hz_mem : z = (0, 1) ∨ z = (2, 6) ∨ z = (3, 5) := by
          simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hz
          rcases hz with ⟨s, hs, hzs⟩
          fin_cases s
          · simp [A] at hzs; exact Or.inl hzs
          · exact absurd rfl hs
          · simp [A] at hzs; exact Or.inr hzs
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · rcases hz_mem with rfl | rfl | rfl <;> (simp [orient2d]; norm_num)
        · simp [centralProj] at hlt; norm_num at hlt
        · exact absurd hlt (lt_irrefl _)
    · refine ⟨by simp [A], ?_, ?_, ?_, ?_⟩
      · intro p hp; simp [A] at hp; rcases hp with rfl | rfl <;> norm_num
      · rw [hunion_eq, hU_eq]; exact hgp_all
      · intro p hp q hq hpq
        simp [A] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        all_goals first | exact absurd rfl hpq | (simp [orient2d]; norm_num)
      · intro p hp q hq hlt z hz
        simp [A] at hp hq
        have hz_mem : z = (0, 1) ∨ z = (-3, 5) ∨ z = (-2, 6) := by
          simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hz
          rcases hz with ⟨s, hs, hzs⟩
          fin_cases s
          · simp [A] at hzs; exact Or.inl hzs
          · simp [A] at hzs; exact Or.inr hzs
          · exact absurd rfl hs
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · rcases hz_mem with rfl | rfl | rfl <;> (simp [orient2d]; norm_num)
        · simp [centralProj] at hlt; norm_num at hlt
        · exact absurd hlt (lt_irrefl _)
  · intro C hC
    have hlen_le : ∀ t : Fin 3, (C t).length ≤ (A t).card := by
      intro t
      have hcap := (hC t).2.2
      have hnd_map : ((C t).map centralProj).Nodup :=
        ErdosSzekeres33.list_nodup_of_x_strictMono hcap.1
      have hnd : (C t).Nodup := List.Nodup.of_map centralProj hnd_map
      have hsub : (C t).toFinset ⊆ A t := by
        intro p hp; exact (hC t).2.1 p (List.mem_toFinset.mp hp)
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card hsub
    have h0 := hlen_le 0
    have h1 := hlen_le 1
    have h2 := hlen_le 2
    rw [hcard0] at h0; rw [hcard1] at h1; rw [hcard2] at h2
    rw [Fin.sum_univ_three]
    omega
  · intro t ht; fin_cases t
    · exact absurd rfl ht
    · change 2 ≤ (A 1).card; omega
    · change 2 ≤ (A 2).card; omega

/-! ### 3. Canonical Kernel Hypothesis-Satisfiability & Conditional-Open-Problem Receipts -/

/-- Conditional-on-open-problem receipt for `thm1_1_layer_bounds`: satisfiability of its
hypotheses is logically equivalent to `¬ ES7Conjecture`. -/
theorem thm1_1_layer_bounds_conditional :
    (∃ (P : Finset (ℝ × ℝ)) (_ : P.card = 33) (_ : NoThreeCollinear P)
      (_ : NoConvexKGon P 7), True) ↔ ¬ ES7Conjecture := by
  unfold ES7Conjecture
  push Not
  constructor
  · rintro ⟨P, hcard, hgp, hno7, _⟩; exact ⟨P, hcard, hgp, hno7⟩
  · rintro ⟨P, hcard, hgp, hno7⟩; exact ⟨P, hcard, hgp, hno7, trivial⟩

/-- Canonical kernel hypothesis-satisfiability witness for `thm1_2_supporting_chord`. -/
theorem thm1_2_supporting_chord_nonvacuous :
    ∃ (P : Finset (ℝ × ℝ)) (k : ℕ) (u v : ℝ × ℝ)
      (_ : 4 ≤ k) (_ : NoThreeCollinear P) (_ : NoConvexKGon P k)
      (_ : u ∈ P \ outerLayer P) (_ : v ∈ P \ outerLayer P) (_ : u ≠ v), True := by
  obtain ⟨hgp, hno6, hu, hv, huv⟩ := sanity_thm1_2_supporting_chord_hypotheses
  exact ⟨{(0, 0), (10, 0), (0, 10), (2, 2), (3, 1)}, 6, (2, 2), (3, 1),
    by omega, hgp, hno6, hu, hv, huv, trivial⟩

/-- Canonical kernel hypothesis-satisfiability witness for `thm1_2_far_chain_visibility`. -/
theorem thm1_2_far_chain_visibility_nonvacuous :
    ∃ (P : Finset (ℝ × ℝ)) (k m w : ℕ)
      (_ : 4 ≤ k) (_ : 3 ≤ m) (_ : 1 ≤ w) (_ : w ≤ m - 2)
      (_ : NoThreeCollinear P) (_ : NoConvexKGon P k)
      (b : Fin m → ℝ × ℝ) (_ : Function.Injective b)
      (_ : ∀ t : Fin m, b t ∈ P \ outerLayer P)
      (_ : ∀ (t : Fin m) (hnext : t.val + 1 < m) (s : Fin m),
        s ≠ t → s ≠ ⟨t.val + 1, hnext⟩ →
        0 < orient2d (b t) (b ⟨t.val + 1, hnext⟩) (b s)), True := by
  obtain ⟨hgp, hno7, hinj, hbin, hccw⟩ := sanity_thm1_2_far_chain_hypotheses
  exact ⟨{(0, 0), (20, 0), (0, 20), (3, 3), (7, 3), (4, 7)}, 7, 3, 1,
    by omega, by omega, by omega, by omega, hgp, hno7,
    (fun t => match t.val with | 0 => (3, 3) | 1 => (7, 3) | _ => (4, 7)),
    hinj, hbin, hccw, trivial⟩

/-- Canonical kernel hypothesis-satisfiability witness for `cor1_3_w5_ax5_forces_7gon`. -/
theorem cor1_3_w5_ax5_forces_7gon_nonvacuous :
    ∃ (χ : SignMap 7) (_ : IsAlternating χ) (_ : SatisfiesAX5Full χ)
      (_ : SatisfiesDumitruW5Fixed χ), True := by
  obtain ⟨χ, halt, hax5, hfix⟩ := sanity_cor1_3_hypotheses
  exact ⟨χ, halt, hax5, hfix, trivial⟩

/-- Canonical kernel hypothesis-satisfiability witness for `thm1_4_strong_valtr_clusters`. -/
theorem thm1_4_strong_valtr_clusters_nonvacuous :
    ∃ (m : ℕ) (A : Fin m → Finset (ℝ × ℝ))
      (_ : Pairwise (fun s t => Disjoint (A s) (A t)))
      (_ : ∀ t : Fin m, (A t).Nonempty)
      (_ : NoConvexKGon (Finset.univ.biUnion A) 7)
      (_ : ∀ t : Fin m, 2 ≤ (A t).card →
        ValtrClusterInFrame (A t) ((Finset.univ.erase t).biUnion A))
      (_ : ∀ (C : Fin m → List (ℝ × ℝ)),
        (∀ t : Fin m, (C t).length ≥ 1 ∧ IsOutwardChain (A t) (C t)) →
        (∑ t : Fin m, (C t).length) ≤ 6), True := by
  obtain ⟨A, hdisj, hne, hno7, hframe, hglue, _⟩ := sanity_thm1_4_hypotheses
  exact ⟨3, A, hdisj, hne, hno7, hframe, hglue, trivial⟩

/-- Canonical kernel hypothesis-satisfiability witness for `thm2_1_reduced_ax5_equiv_full`. -/
theorem thm2_1_reduced_ax5_equiv_full_nonvacuous :
    ∃ (n : ℕ) (χ : SignMap n) (_ : IsAlternating χ), True := by
  obtain ⟨χ, halt, _, _⟩ := sanity_n5_cc_witness
  exact ⟨5, χ, halt, trivial⟩

/-- Canonical kernel hypothesis-satisfiability witness for `thm2_2_es_geo4_4_le_5`. -/
theorem thm2_2_es_geo4_4_le_5_nonvacuous :
    ∃ (χ : SignMap 5) (_ : IsAlternating χ) (_ : SatisfiesGeo4 χ), True := by
  obtain ⟨χ, halt, hg4, _⟩ := sanity_n5_cc_witness
  exact ⟨χ, halt, hg4, trivial⟩

/-- Canonical kernel hypothesis-satisfiability witness for `thm2_2_es_ax5_4_le_5`. -/
theorem thm2_2_es_ax5_4_le_5_nonvacuous :
    ∃ (χ : SignMap 5) (_ : IsAlternating χ) (_ : SatisfiesAX5Full χ), True := by
  obtain ⟨χ, halt, _, hax5⟩ := sanity_n5_cc_witness
  exact ⟨χ, halt, hax5, trivial⟩

/-! ### 4. Complete Trusted-Definition-Surface Calibration Tests -/

theorem sanity_orient2d_ne : orient2d (0, 0) (1, 0) (0, 1) ≠ 0 := by
  unfold orient2d; norm_num

theorem sanity_xDistinct_pos : XDistinct ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)) := by
  intro p hp q hq hpq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  all_goals first | exact absurd rfl hpq | norm_num

theorem sanity_xDistinct_neg : ¬ XDistinct ({(0, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
  intro h
  exact h (0, 0) (by simp) (0, 1) (by simp) (by norm_num) rfl

theorem sanity_inConvexPosition_pos :
    InConvexPosition ({(0, 0)} : Finset (ℝ × ℝ)) := by
  intro x hx
  simp only [Finset.mem_singleton] at hx
  subst hx
  simp

theorem sanity_noConvexKGon_neg :
    ¬ NoConvexKGon ({(0, 0)} : Finset (ℝ × ℝ)) 1 := by
  intro h
  exact h {(0, 0)} (Finset.Subset.refl _) (by simp) sanity_inConvexPosition_pos

theorem sanity_outerLayer_ne : outerLayer ({(0, 0)} : Finset (ℝ × ℝ)) ≠ ∅ := by
  intro h
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ outerLayer ({(0, 0)} : Finset (ℝ × ℝ)) := by
    unfold outerLayer
    simp
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

theorem sanity_convexLayerSizesFuel_pos :
    convexLayerSizesFuel 0 (∅ : Finset (ℝ × ℝ)) = [] := rfl

theorem sanity_convexLayerSizesFuel_neg :
    convexLayerSizesFuel 0 (∅ : Finset (ℝ × ℝ)) ≠ [1] := by
  unfold convexLayerSizesFuel; decide

theorem sanity_convexLayerSizes_ne :
    convexLayerSizes (∅ : Finset (ℝ × ℝ)) ≠ [1] := by
  unfold convexLayerSizes convexLayerSizesFuel; decide

theorem sanity_isCup_neg : ¬ IsCup [(0, 0), (1, 1), (2, 0)] := by
  intro h
  have h0 := h.2 0 (by simp)
  simp [orient2d] at h0
  norm_num at h0

theorem sanity_isCap_neg : ¬ IsCap [(0, 0), (1, 0), (2, 1)] :=
  sanity_isCup_pos_and_not_cap.2

theorem sanity_noCup_pos : NoCup (∅ : Finset (ℝ × ℝ)) 3 := by
  intro L hlen hmem _
  have h0 := hmem (L[0]'(by omega)) (List.getElem_mem _)
  exact Finset.notMem_empty _ h0

theorem sanity_noCup_neg :
    ¬ NoCup ({(0, 0), (1, 0), (2, 1)} : Finset (ℝ × ℝ)) 3 := by
  intro h
  exact h [(0, 0), (1, 0), (2, 1)] rfl (by intro p hp; simp at hp ⊢; exact hp)
    sanity_isCup_pos_and_not_cap.1

theorem sanity_noCap_pos : NoCap (∅ : Finset (ℝ × ℝ)) 3 := by
  intro L hlen hmem _
  have h0 := hmem (L[0]'(by omega)) (List.getElem_mem _)
  exact Finset.notMem_empty _ h0

theorem sanity_noCap_neg :
    ¬ NoCap ({(0, 0), (1, 1), (2, 0)} : Finset (ℝ × ℝ)) 3 := by
  intro h
  refine h [(0, 0), (1, 1), (2, 0)] rfl (by intro p hp; simp at hp ⊢; exact hp) ⟨?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this; simp [orient2d]

theorem sanity_centralProj_pos : centralProj (2, 1) = (2, -1) := by
  unfold centralProj; norm_num

theorem sanity_centralProj_neg : centralProj (2, 1) ≠ (0, 0) := by
  unfold centralProj; norm_num

theorem sanity_isOutwardChain_neg :
    ¬ IsOutwardChain (∅ : Finset (ℝ × ℝ)) [(0, 1)] := by
  intro h
  exact Finset.notMem_empty _ (h.1 (0, 1) (by simp))

theorem sanity_valtrClusterInFrame_neg :
    ¬ ValtrClusterInFrame (∅ : Finset (ℝ × ℝ)) ∅ := by
  intro h
  exact Finset.not_nonempty_empty h.1

theorem sanity_validLayerSignature_neg :
    ¬ ValidLayerSignature 33 7 [7, 6, 6, 6, 5, 3] :=
  sanity_validLayerSignature_pos_and_neg.2

theorem sanity_hasInnerSixGon_pos : hasInnerSixGon [3, 6] = true := rfl

theorem sanity_hasInnerSixGon_neg : hasInnerSixGon [6, 3] ≠ true := by decide

theorem sanity_allLayersGeThree_pos : allLayersGeThree [3, 4] = true := rfl

theorem sanity_allLayersGeThree_neg : allLayersGeThree [3, 2] ≠ true := by decide

theorem sanity_dumitruSubcubes_pos : dumitruSubcubes [6, 6, 4] = 15 := rfl

theorem sanity_dumitruSubcubes_neg : dumitruSubcubes [6, 6, 4] ≠ 12 := by decide

theorem sanity_survivingSubcubes_pos : survivingSubcubes [6, 6, 4] = 12 := rfl

theorem sanity_survivingSubcubes_neg : survivingSubcubes [6, 6, 4] ≠ 15 := by decide

theorem sanity_pd3_pos : PairwiseDistinct3 (0 : Fin 3) 1 2 := by decide

theorem sanity_pd3_neg : ¬ PairwiseDistinct3 (0 : Fin 3) 0 2 := by decide

theorem sanity_pd5_pos : PairwiseDistinct5 (0 : Fin 5) 1 2 3 4 := by decide

theorem sanity_pd5_neg : ¬ PairwiseDistinct5 (0 : Fin 5) 0 2 3 4 := by decide

theorem sanity_isAlternating_neg :
    ¬ IsAlternating (fun (_ _ _ : Fin 3) => true) := by
  intro h
  have h1 := h.2 0 1 2 (by decide)
  simp at h1

theorem sanity_cyc4Pattern_pos :
    cyc4Pattern (fun (_ _ _ : Fin 4) => true) 0 1 2 3 = (true, true, true, true) := rfl

theorem sanity_cyc4Pattern_neg :
    cyc4Pattern (fun (_ _ _ : Fin 4) => true) 0 1 2 3 ≠ (true, false, true, false) := by decide

theorem sanity_isForbiddenCyc4_pos :
    isForbiddenCyc4 (true, false, true, false) = true := rfl

theorem sanity_isForbiddenCyc4_neg :
    isForbiddenCyc4 (true, true, true, true) ≠ true := by decide

theorem sanity_isConvexCyc4_pos :
    isConvexCyc4 (true, true, true, true) = true := rfl

theorem sanity_isConvexCyc4_neg :
    isConvexCyc4 (true, true, true, false) ≠ true := by decide

theorem sanity_satisfiesGeo4_neg :
    ¬ SatisfiesGeo4 (fun a b c : Fin 4 =>
      decide ((a, b, c) = (0, 1, 2) ∨ (a, b, c) = (2, 3, 0))) := by
  intro h
  have h1 := h 0 1 2 3 (by decide) (by decide) (by decide)
  simp [cyc4Pattern, isForbiddenCyc4] at h1

theorem sanity_satisfiesAX5Full_neg :
    ¬ SatisfiesAX5Full (fun a b c : Fin 5 => decide ((a, b, c) ≠ (0, 2, 4))) := by
  intro h
  have h1 := h 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp at h1

theorem sanity_satisfiesAX5Reduced_pos :
    SatisfiesAX5Reduced (fun (_ _ _ : Fin 5) => true) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _; rfl

theorem sanity_satisfiesAX5Reduced_neg :
    ¬ SatisfiesAX5Reduced (fun a b c : Fin 5 => decide ((a, b, c) ≠ (0, 2, 4))) := by
  intro h
  have h1 := h 0 1 2 3 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp at h1

theorem sanity_isCCSystem_pos : ∃ χ : SignMap 5, IsCCSystem χ := by
  obtain ⟨χ, halt, hg4, hax5⟩ := sanity_n5_cc_witness
  exact ⟨χ, halt, hg4, hax5⟩

theorem sanity_isCCSystem_neg : ¬ IsCCSystem (fun (_ _ _ : Fin 3) => true) := by
  intro h
  exact sanity_isAlternating_neg h.1

theorem sanity_isSignotopeQuad_pos :
    isSignotopeQuad true true false false = true := rfl

theorem sanity_isSignotopeQuad_neg :
    isSignotopeQuad true false true false ≠ true := by decide

theorem sanity_isRank3Signotope_pos :
    IsRank3Signotope (altOfOrdered (fun (_ _ _ : Fin 4) => true)) := by
  refine ⟨ErdosSzekeres33.altOfOrdered_isAlternating _, ?_⟩
  intro a b c d hab hbc hcd
  simp [altOfOrdered, hab, hbc, hcd, lt_trans hab hbc,
    lt_trans hbc hcd, isSignotopeQuad]

theorem sanity_isRank3Signotope_neg :
    ¬ IsRank3Signotope (fun (_ _ _ : Fin 3) => true) := by
  intro h
  exact sanity_isAlternating_neg h.1

theorem sanity_isConvexKGonChirotope_pos :
    IsConvexKGonChirotope (fun (_ _ _ : Fin 4) => true) Finset.univ 4 := by
  refine ⟨by decide, ?_⟩
  intro a _ b _ c _ d _ _ _ _
  rfl

theorem sanity_isConvexKGonChirotope_neg :
    ¬ IsConvexKGonChirotope (fun (_ _ _ : Fin 4) => true) ∅ 4 := by
  intro h
  have hcard := h.1
  simp at hcard

theorem sanity_noConvexKGonChirotope_pos :
    NoConvexKGonChirotope (fun (_ _ _ : Fin 3) => true) 4 := by
  intro S hS
  have hcard := hS.1
  have hle : S.card ≤ 3 := by
    have := Finset.card_le_univ S
    simpa using this
  omega

theorem sanity_noConvexKGonChirotope_neg :
    ¬ NoConvexKGonChirotope (fun (_ _ _ : Fin 4) => true) 4 := by
  intro h
  exact h Finset.univ sanity_isConvexKGonChirotope_pos

theorem sanity_altOfOrdered_pos :
    altOfOrdered (fun (_ _ _ : Fin 3) => true) 0 1 2 = true := rfl

theorem sanity_altOfOrdered_neg :
    altOfOrdered (fun (_ _ _ : Fin 3) => true) 0 2 1 ≠ true := by decide

theorem sanity_litOf_pos :
    (litOf (0 : Fin 3) 1 2 (by decide) true).2 = true := rfl

theorem sanity_litOf_neg :
    (litOf (0 : Fin 3) 2 1 (by decide) true).2 ≠ true := by decide

theorem sanity_ax5Clause_pos :
    (ax5Clause (0 : Fin 5) 1 2 3 4 (by decide)).card = 6 := by decide

theorem sanity_ax5Clause_neg :
    (ax5Clause (0 : Fin 5) 1 2 3 4 (by decide)).card ≠ 0 := by decide

theorem sanity_fullTuples5_pos : fullTuples5 0 = ∅ := by
  ext t; exact Fin.elim0 t.1

theorem sanity_fullTuples5_neg : fullTuples5 5 ≠ ∅ := by
  intro h
  have hmem : ((0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)) ∈ fullTuples5 5 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

theorem sanity_reducedTuples5_pos : reducedTuples5 0 = ∅ := by
  ext t; exact Fin.elim0 t.1

theorem sanity_reducedTuples5_neg : reducedTuples5 5 ≠ ∅ := by
  intro h
  have hmem : ((0 : Fin 5), (1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)) ∈ reducedTuples5 5 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by decide, by decide⟩
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

theorem sanity_fullAX5Clauses_pos : fullAX5Clauses 0 = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false, fullAX5Clauses, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists, not_exists]
  intro t
  exact Fin.elim0 t.1

theorem sanity_fullAX5Clauses_neg : (fullAX5Clauses 5).card ≠ 0 := by
  have h := thm2_1_clause_set_and_count 5
  rw [← h.1, h.2]
  decide

theorem sanity_reducedAX5Clauses_pos : reducedAX5Clauses 0 = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false, reducedAX5Clauses, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists, not_exists]
  intro t
  exact Fin.elim0 t.1

theorem sanity_reducedAX5Clauses_neg : (reducedAX5Clauses 5).card ≠ 0 := by
  rw [(thm2_1_clause_set_and_count 5).2]
  decide

theorem sanity_satisfiesDumitruW5Fixed_neg :
    ¬ SatisfiesDumitruW5Fixed (fun (_ _ _ : Fin 7) => false) := by
  intro h
  have h1 := h.1 1 2 3 (by decide) (by decide) (by decide)
  cases h1

theorem sanity_w5Completion_pos : w5Completion 0 0 2 3 = false := rfl

theorem sanity_w5Completion_neg : w5Completion 63 0 2 3 ≠ false := by decide

theorem sanity_countW5_pos : countW5 SatisfiesGeo4 = 40 :=
  cor1_3_64_completions.1

theorem sanity_countW5_neg : countW5 SatisfiesGeo4 ≠ 64 := by
  rw [cor1_3_64_completions.1]; decide

theorem sanity_signMap5OfMask_pos : signMap5OfMask 0 0 1 2 = false := rfl

theorem sanity_signMap5OfMask_neg : signMap5OfMask 1 0 1 2 ≠ false := by decide

theorem sanity_countMasks5_pos : countMasks5 SatisfiesGeo4 = 544 :=
  thm2_2_axiom_hierarchy_n5.1

theorem sanity_countMasks5_neg : countMasks5 SatisfiesGeo4 ≠ 1024 := by
  rw [thm2_2_axiom_hierarchy_n5.1]; decide

theorem sanity_signMap6OfMask_pos : signMap6OfMask 0 0 1 2 = false := rfl

theorem sanity_signMap6OfMask_neg : signMap6OfMask 1 0 1 2 ≠ false := by decide

theorem sanity_signMap6OfMask_last : signMap6OfMask 524288 3 4 5 = true := by decide

theorem sanity_countMasks6_pos : countMasks6 SatisfiesGeo4 = 173128 :=
  prop16_n6_axiom_census.1

theorem sanity_countMasks6_neg : countMasks6 SatisfiesGeo4 ≠ 1048576 := by
  rw [prop16_n6_axiom_census.1]; decide

/-- Planted mutant for `prop16_signMap6OfMask_bijective`: the constant-`true` map is not
alternating, and no mask agrees with it on all pairwise-distinct triples. -/
theorem sanity_signMap6OfMask_mutant :
    ¬ IsAlternating (fun (_ _ _ : Fin 6) => true) ∧
    ¬ ∃ m : Fin 1048576, ∀ a b c : Fin 6,
      PairwiseDistinct3 a b c → signMap6OfMask m a b c = true := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => ?_⟩
  · have h1 := h.2 0 1 2 (by decide)
    cases h1
  · have h1 := hm 0 1 2 (by decide)
    have h2 := hm 0 2 1 (by decide)
    have h3 := (prop16_signMap6OfMask_bijective.1 m).2 0 1 2 (by decide)
    rw [h1, h2] at h3
    cases h3

theorem sanity_countConvex4Subsets_pos :
    ∃ χ : SignMap 9, countConvex4Subsets χ = 50 := by
  obtain ⟨χ, _, _, _, hc⟩ := thm2_3_es_geo4_5_ge_11.1
  exact ⟨χ, hc⟩

theorem sanity_countConvex4Subsets_neg :
    countConvex4Subsets (fun (_ _ _ : Fin 3) => true) ≠ 1 := by
  unfold countConvex4Subsets
  have hempty : (open Classical in
      (Finset.univ : Finset (Finset (Fin 3))).filter
        (fun S => IsConvexKGonChirotope (fun (_ _ _ : Fin 3) => true) S 4)) = ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact sanity_noConvexKGonChirotope_pos S
  rw [hempty]
  decide

/-- Canonical kernel hypothesis-satisfiability witness for the `IsAlternating` binder of
`prop16_signMap6OfMask_bijective`. -/
theorem prop16_signMap6OfMask_bijective_nonvacuous :
    ∃ (χ : SignMap 6) (_ : IsAlternating χ), True :=
  ⟨signMap6OfMask 0, prop16_signMap6OfMask_bijective.1 0, trivial⟩

end ErdosSzekeres33Sanity
