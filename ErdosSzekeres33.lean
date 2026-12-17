module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Defs
public import ErdosSzekeres33.AX5Equiv
public import ErdosSzekeres33.ConvexLayers
public import ErdosSzekeres33.CupCapAndValtr
public import ErdosSzekeres33.ETVWitnesses
public import ErdosSzekeres33.Census6
public import ErdosSzekeres33.Census6Geo4
public import ErdosSzekeres33.Census6AX5
public import ErdosSzekeres33.Census6CC
public import ErdosSzekeres33.Census6Sig

@[expose] public section

namespace ErdosSzekeres33

/-- Combined clause-set identity and exact universal clause count (`Theorem 2.1`, Part 2). -/
theorem thm2_1_clause_set_and_count (n : ℕ) :
    reducedAX5Clauses n = fullAX5Clauses n ∧
    (reducedAX5Clauses n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3 :=
  ⟨thm2_1_clause_set_eq n, (thm2_1_clause_card_formula n).1⟩

/-- Combined exact Tier-0 threshold `ES_T(4) = 9` (`Theorem 2.2`, Part 3). -/
theorem thm2_2_es_tier0_4_exact :
    (∃ χ : SignMap 8, IsAlternating χ ∧ NoConvexKGonChirotope χ 4) ∧
    (∀ χ : SignMap 9, IsAlternating χ → ¬ NoConvexKGonChirotope χ 4) :=
  ⟨⟨tier0Witness8, thm2_2_es_tier0_4_lower⟩, thm2_2_es_tier0_4_upper⟩

/-- Combined planar cup-cap walls and Erdős–Tuza–Valtr / Erdős–Szekeres lower bounds (`Prong 3`). -/
theorem prong3_cup_cap_and_etv_bounds :
    (∀ n ∈ ({33, 34, 35} : Finset ℕ), ∃ P : Finset (ℝ × ℝ),
      P.card = n ∧ XDistinct P ∧ NoThreeCollinear P ∧ NoCup P 6 ∧ NoCap P 5) ∧
    (∃ Q : Finset (ℝ × ℝ),
      Q.card = 126 ∧ XDistinct Q ∧ NoThreeCollinear Q ∧ NoCup Q 7 ∧ NoCap Q 6) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 25 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 7 ∧ NoCap P 5 ∧ NoCup P 6) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 31 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 7 ∧ NoCap P 6 ∧ NoCup P 7) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 16 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 6) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 32 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 7) :=
  ⟨prong3_cup_cap_walls.1, prong3_cup_cap_walls.2, prong3_etv_bounds.1,
   prong3_etv_bounds.2.1, prong3_etv_bounds.2.2.1, prong3_etv_bounds.2.2.2⟩

/-- Exact `n = 6` axiom census over all `2^20 = 1,048,576` alternating triple systems on
`Fin 6` (`Proposition 16`, Part 1). -/
theorem prop16_n6_axiom_census :
    countMasks6 SatisfiesGeo4 = 173128 ∧
    countMasks6 SatisfiesAX5Full = 23808 ∧
    countMasks6 IsCCSystem = 11904 ∧
    countMasks6 IsRank3Signotope = 908 :=
  ⟨census6_geo4, census6_ax5, census6_cc, census6_sig⟩

end ErdosSzekeres33
