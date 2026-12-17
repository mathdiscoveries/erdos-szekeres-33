module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Defs
public import ErdosSzekeres33.ConvexLayers
public import ErdosSzekeres33.CupCapAndValtr
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Prong 3: Convex-Polygon Cap/Cup Decomposition; Erdős–Tuza–Valtr (1996) Lower Bounds

Proves unconditionally in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard
axioms only):

1. **Upper-Cap / Lower-Cup Decomposition (`convex_gon_cap_cup_decomp`):**
   Every `x`-distinct general-position finite set `S ⊂ ℝ²` in strictly convex position
   (`|S| ≥ 2`) decomposes into an upper cap `U` and a lower cup `D` sharing its leftmost
   and rightmost points, with `U.length + D.length = S.card + 2`.
2. **Universal Erdős–Tuza–Valtr (1996) Lower Bound (`etv_lower_bound`):**
   For all `k, a, b` with `2 ≤ a ≤ k`, `2 ≤ b ≤ k`, and `k + 2 ≤ a + b`, constructs an
   `x`-distinct general-position finite set `P ⊂ ℝ²` of exact cardinality
   `∑ i ∈ Finset.Icc (k - b) (a - 2), Nat.choose (k - 2) i` with `NoConvexKGon P k`,
   `NoCap P a`, and `NoCup P b`.
3. **Prong 3 Certified Lower-Bound Corollaries (`prong3_etv_bounds`):**
   - `N(7, 5, 6) ≥ 25` (attaining the open conjecture `N_{ETV-conj}(7, 5, 6) = 25`),
   - `N(7, 6, 7) ≥ 31` (attaining the open conjecture `N_{ETV-conj}(7, 6, 7) = 31`),
   - `ES(6) ≥ 17` (explicit `16`-point `6`-gon-free planar set),
   - `ES(7) ≥ 33` (explicit `32`-point `7`-gon-free planar set).
-/

@[expose] public section

namespace ErdosSzekeres33

/-! ### 1. Upper-Cap / Lower-Cup Decomposition of a Convex `m`-Gon -/

/-- Exact vertical height difference between chord `[a, c]` at `x = b.1` and `b.2`. -/
lemma chord_height_diff {a b c : ℝ × ℝ} (hac : a.1 < c.1) :
    let t := (b.1 - a.1) / (c.1 - a.1)
    ((1 - t) • a + t • c).1 = b.1 ∧
    ((1 - t) • a + t • c).2 - b.2 = orient2d a b c / (c.1 - a.1) := by
  intro t
  have hne : c.1 - a.1 ≠ 0 := ne_of_gt (by linarith)
  constructor
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
    field_simp [hne]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t, orient2d]
    field_simp [hne]; ring

/-- If `p_L.1 ≤ a.1 < b.1 < c.1 ≤ p_R.1` with `orient2d p_L p_R b > 0` and `orient2d a b c > 0`,
then `b` lies inside `convexHull ℝ {p_L, p_R, a, c}`. -/
lemma mem_convexHull_four_of_above_below {pL pR a b c : ℝ × ℝ}
    (hLa : pL.1 ≤ a.1) (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcR : c.1 ≤ pR.1)
    (h1 : 0 < orient2d pL pR b) (h2 : 0 < orient2d a b c) :
    b ∈ convexHull ℝ ({pL, pR, a, c} : Set (ℝ × ℝ)) := by
  have hac : a.1 < c.1 := lt_trans hab hbc
  have hLR : pL.1 < pR.1 := by linarith
  let t : ℝ := (b.1 - a.1) / (c.1 - a.1)
  let s : ℝ := (b.1 - pL.1) / (pR.1 - pL.1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let qTop : ℝ × ℝ := (1 - t) • a + t • c
  let qBot : ℝ × ℝ := (1 - s) • pL + s • pR
  have htop := chord_height_diff (a := a) (b := b) (c := c) hac
  have hbot := chord_height_diff (a := pL) (b := b) (c := pR) hLR
  have htop_gt : b.2 < qTop.2 := by
    have hpos : 0 < orient2d a b c / (c.1 - a.1) := div_pos h2 (by linarith)
    linarith [htop.2]
  have hbot_lt : qBot.2 < b.2 := by
    have hneg : orient2d pL b pR < 0 := by rw [orient2d_swap23]; linarith
    have hdiv : orient2d pL b pR / (pR.1 - pL.1) < 0 := div_neg_of_neg_of_pos hneg (by linarith)
    linarith [hbot.2]
  have hqTop_mem : qTop ∈ convexHull ℝ ({pL, pR, a, c} : Set (ℝ × ℝ)) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by linarith) ht0 (by linarith)
  have hqBot_mem : qBot ∈ convexHull ℝ ({pL, pR, a, c} : Set (ℝ × ℝ)) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by linarith) hs0 (by linarith)
  let lam : ℝ := (qTop.2 - b.2) / (qTop.2 - qBot.2)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have htop1 : qTop.1 = b.1 := htop.1
  have hbot1 : qBot.1 = b.1 := hbot.1
  have hcomb : (1 - lam) • qTop + lam • qBot = b := by
    have hne : qTop.2 - qBot.2 ≠ 0 := ne_of_gt (by linarith)
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, htop1, hbot1]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, lam]
      field_simp [hne]; ring
  rw [← hcomb]
  exact (convex_convexHull ℝ _) hqTop_mem hqBot_mem (by linarith) hlam0 (by linarith)

/-- Sort a finite `x`-distinct set of planar points strictly by `x`-coordinate
(using lexicographic order `Lex (ℝ × ℝ)` to break ties). -/
noncomputable def sortByX (S : Finset (ℝ × ℝ)) : List (ℝ × ℝ) :=
  ((S.image toLex).sort (· ≤ ·)).map ofLex

lemma sortByX_mem {S : Finset (ℝ × ℝ)} {p : ℝ × ℝ} : p ∈ sortByX S ↔ p ∈ S := by
  rcases p with ⟨x, y⟩
  simp [sortByX, Finset.mem_sort]

lemma sortByX_length (S : Finset (ℝ × ℝ)) : (sortByX S).length = S.card := by
  simp [sortByX, Finset.length_sort, Finset.card_image_of_injective _ toLex.injective]

lemma sortByX_x_strictMono {S : Finset (ℝ × ℝ)} (hxd : XDistinct S) :
    ∀ i : ℕ, (h : i + 1 < (sortByX S).length) →
      ((sortByX S)[i]'(by omega)).1 < ((sortByX S)[i + 1]'h).1 := by
  let Llex := (S.image toLex).sort (· ≤ ·)
  have hpw : Llex.Pairwise (· ≤ ·) := (S.image toLex).pairwise_sort (· ≤ ·)
  have hnd : Llex.Nodup := (S.image toLex).sort_nodup (· ≤ ·)
  intro i hi
  have hi' : i + 1 < Llex.length := by simpa [sortByX, Llex] using hi
  have hlex : Llex[i]'(by omega) ≤ Llex[i + 1]'hi' :=
    (List.pairwise_iff_getElem.mp hpw) i (i + 1) (by omega) hi' (by omega)
  have hle : ((sortByX S)[i]'(by omega)).1 ≤ ((sortByX S)[i + 1]'hi).1 := by
    simp only [sortByX, List.getElem_map]
    rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hne : (sortByX S)[i]'(by omega) ≠ (sortByX S)[i + 1]'hi := by
    intro heq
    have hlex_eq : Llex[i]'(by omega) = Llex[i + 1]'hi' := by
      have := congrArg toLex heq
      simp only [sortByX, List.getElem_map, toLex_ofLex] at this
      exact this
    have hfin := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi'⟩) hlex_eq
    have hval : i = i + 1 := congrArg (Fin.val : Fin Llex.length → ℕ) hfin
    omega
  exact lt_of_le_of_ne hle (hxd _ (sortByX_mem.mp (List.getElem_mem _))
    _ (sortByX_mem.mp (List.getElem_mem hi)) hne)

/-- **Upper-Cap / Lower-Cup Decomposition of a Convex `m`-Gon:**
Every `x`-distinct general-position finite set `S ⊂ ℝ²` in strictly convex position
with `|S| ≥ 2` admits a cap `U` and a cup `D` contained in `S` whose lengths satisfy
`U.length + D.length = S.card + 2` (and `2 ≤ U.length`, `2 ≤ D.length`), and every
point of `S` lies in `U` or `D`. -/
theorem convex_gon_cap_cup_decomp {S : Finset (ℝ × ℝ)}
    (hcard : 2 ≤ S.card) (hxd : XDistinct S) (hgp : NoThreeCollinear S)
    (hconv : InConvexPosition S) :
    ∃ U D : List (ℝ × ℝ),
      IsCap U ∧ IsCup D ∧
      (∀ p ∈ U, p ∈ S) ∧ (∀ p ∈ D, p ∈ S) ∧
      (∃ pR ∈ S, pR ∈ D ∧ ∀ y ∈ S, y.1 ≤ pR.1) ∧
      2 ≤ U.length ∧ 2 ≤ D.length ∧
      U.length + D.length = S.card + 2 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_min_image S Prod.fst hSne with ⟨pL, hpL, hminL⟩
  rcases Finset.exists_max_image S Prod.fst hSne with ⟨pR, hpR, hmaxR⟩
  have hpLR : pL ≠ pR := by
    intro heq
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x, hx, y, hy, hxy⟩
    have hx1 : x.1 = pL.1 := le_antisymm (heq ▸ hmaxR x hx) (hminL x hx)
    have hy1 : y.1 = pL.1 := le_antisymm (heq ▸ hmaxR y hy) (hminL y hy)
    exact hxd x hx y hy hxy (hx1.trans hy1.symm)
  have hLR_x : pL.1 < pR.1 := lt_of_le_of_ne (hminL pR hpR) (hxd pL hpL pR hpR hpLR)
  let S_mid : Finset (ℝ × ℝ) := (S.erase pL).erase pR
  let Uset : Finset (ℝ × ℝ) := insert pL (insert pR (S_mid.filter (fun q => 0 < orient2d pL pR q)))
  let Dset : Finset (ℝ × ℝ) := insert pL (insert pR (S_mid.filter (fun q => orient2d pL pR q < 0)))
  have hUsub : Uset ⊆ S := by
    intro x hx
    simp only [Uset, Finset.mem_insert, Finset.mem_filter, S_mid, Finset.mem_erase] at hx
    rcases hx with rfl | rfl | ⟨⟨_, _, hxS⟩, _⟩ <;> assumption
  have hDsub : Dset ⊆ S := by
    intro x hx
    simp only [Dset, Finset.mem_insert, Finset.mem_filter, S_mid, Finset.mem_erase] at hx
    rcases hx with rfl | rfl | ⟨⟨_, _, hxS⟩, _⟩ <;> assumption
  have hSmid_card : S_mid.card + 2 = S.card := by
    have hpR_in : pR ∈ S.erase pL := Finset.mem_erase.mpr ⟨hpLR.symm, hpR⟩
    rw [Finset.card_erase_of_mem hpR_in, Finset.card_erase_of_mem hpL]
    omega
  have hpart : (S_mid.filter (fun q => 0 < orient2d pL pR q)).card +
      (S_mid.filter (fun q => orient2d pL pR q < 0)).card = S_mid.card := by
    have hdisj : Disjoint (S_mid.filter (fun q => 0 < orient2d pL pR q))
        (S_mid.filter (fun q => orient2d pL pR q < 0)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by linarith)
    have hunion : S_mid.filter (fun q => 0 < orient2d pL pR q) ∪
        S_mid.filter (fun q => orient2d pL pR q < 0) = S_mid := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      · intro hq
        have hqR : q ≠ pR := Finset.ne_of_mem_erase hq
        have hqL : q ≠ pL := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
        have hqS : q ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
        rcases lt_or_gt_of_ne (hgp pL hpL pR hpR q hqS hpLR hqL.symm hqR.symm) with hlt | hgt
        · exact Or.inr ⟨hq, hlt⟩
        · exact Or.inl ⟨hq, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hUcard : Uset.card = (S_mid.filter (fun q => 0 < orient2d pL pR q)).card + 2 := by
    simp only [Uset]
    rw [Finset.card_insert_of_notMem (by simp [hpLR, S_mid]),
        Finset.card_insert_of_notMem (by simp [S_mid])]
  have hDcard : Dset.card = (S_mid.filter (fun q => orient2d pL pR q < 0)).card + 2 := by
    simp only [Dset]
    rw [Finset.card_insert_of_notMem (by simp [hpLR, S_mid]),
        Finset.card_insert_of_notMem (by simp [S_mid])]
  let U := sortByX Uset
  let D := sortByX Dset
  have hUxd : XDistinct Uset := fun p hp q hq => hxd p (hUsub hp) q (hUsub hq)
  have hDxd : XDistinct Dset := fun p hp q hq => hxd p (hDsub hp) q (hDsub hq)
  have hUcap : IsCap U := by
    refine ⟨sortByX_x_strictMono hUxd, ?_⟩
    intro i hi
    let a := U[i]'(by omega)
    let b := U[i + 1]'(by omega)
    let c := U[i + 2]'hi
    have haU : a ∈ Uset := sortByX_mem.mp (List.getElem_mem _)
    have hbU : b ∈ Uset := sortByX_mem.mp (List.getElem_mem _)
    have hcU : c ∈ Uset := sortByX_mem.mp (List.getElem_mem hi)
    have hab : a.1 < b.1 := sortByX_x_strictMono hUxd i (show i + 1 < U.length by omega)
    have hbc : b.1 < c.1 := sortByX_x_strictMono hUxd (i + 1) hi
    have hLa : pL.1 ≤ a.1 := hminL a (hUsub haU)
    have hcR : c.1 ≤ pR.1 := hmaxR c (hUsub hcU)
    have hb_neL : b ≠ pL := fun h => by rw [h] at hab; linarith
    have hb_neR : b ≠ pR := fun h => by rw [h] at hbc; linarith
    have hb_pos : 0 < orient2d pL pR b := by
      simp only [Uset, Finset.mem_insert, Finset.mem_filter] at hbU
      rcases hbU with h | h | ⟨_, hpos⟩
      · exact absurd h hb_neL
      · exact absurd h hb_neR
      · exact hpos
    have hnz : orient2d a b c ≠ 0 :=
      hgp a (hUsub haU) b (hUsub hbU) c (hUsub hcU)
        (fun h => by rw [h] at hab; exact lt_irrefl _ hab)
        (fun h => by rw [h] at hab; linarith)
        (fun h => by rw [h] at hbc; exact lt_irrefl _ hbc)
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · exact hlt
    · exfalso
      have hmem4 := mem_convexHull_four_of_above_below hLa hab hbc hcR hb_pos hgt
      apply hconv b (hUsub hbU)
      refine convexHull_mono ?_ hmem4
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [Finset.mem_coe, Finset.mem_erase]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hb_neL.symm, hpL⟩
      · exact ⟨hb_neR.symm, hpR⟩
      · exact ⟨fun h => by rw [h] at hab; exact lt_irrefl _ hab, hUsub haU⟩
      · exact ⟨fun h => by rw [h] at hbc; exact lt_irrefl _ hbc, hUsub hcU⟩
  have hDcup : IsCup D := by
    refine ⟨sortByX_x_strictMono hDxd, ?_⟩
    intro i hi
    let a := D[i]'(by omega)
    let b := D[i + 1]'(by omega)
    let c := D[i + 2]'hi
    have haD : a ∈ Dset := sortByX_mem.mp (List.getElem_mem _)
    have hbD : b ∈ Dset := sortByX_mem.mp (List.getElem_mem _)
    have hcD : c ∈ Dset := sortByX_mem.mp (List.getElem_mem hi)
    have hab : a.1 < b.1 := sortByX_x_strictMono hDxd i (show i + 1 < D.length by omega)
    have hbc : b.1 < c.1 := sortByX_x_strictMono hDxd (i + 1) hi
    have hLa : pL.1 ≤ a.1 := hminL a (hDsub haD)
    have hcR : c.1 ≤ pR.1 := hmaxR c (hDsub hcD)
    have hb_neL : b ≠ pL := fun h => by rw [h] at hab; linarith
    have hb_neR : b ≠ pR := fun h => by rw [h] at hbc; linarith
    have hb_neg : orient2d pL pR b < 0 := by
      simp only [Dset, Finset.mem_insert, Finset.mem_filter] at hbD
      rcases hbD with h | h | ⟨_, hneg⟩
      · exact absurd h hb_neL
      · exact absurd h hb_neR
      · exact hneg
    have hnz : orient2d a b c ≠ 0 :=
      hgp a (hDsub haD) b (hDsub hbD) c (hDsub hcD)
        (fun h => by rw [h] at hab; exact lt_irrefl _ hab)
        (fun h => by rw [h] at hab; linarith)
        (fun h => by rw [h] at hbc; exact lt_irrefl _ hbc)
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · exfalso
      -- Negate y-coordinates to reuse mem_convexHull_four_of_above_below!
      let flip (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
      have h1 : 0 < orient2d (flip pL) (flip pR) (flip b) := by
        unfold flip orient2d at *; linarith
      have h2 : 0 < orient2d (flip a) (flip b) (flip c) := by
        unfold flip orient2d at *; linarith
      have hmem4 := mem_convexHull_four_of_above_below (pL := flip pL) (pR := flip pR)
        (a := flip a) (b := flip b) (c := flip c) hLa hab hbc hcR h1 h2
      have hmem4' : b ∈ convexHull ℝ ({pL, pR, a, c} : Set (ℝ × ℝ)) := by
        have hcoe : ({flip pL, flip pR, flip a, flip c} : Set (ℝ × ℝ)) =
            (({flip pL, flip pR, flip a, flip c} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by simp
        rw [hcoe] at hmem4
        rcases mem_convexHull_finset_iff.mp hmem4 with ⟨w, hw0, hw1, hsum⟩
        have hfin : ({pL, pR, a, c} : Set (ℝ × ℝ)) =
            (({pL, pR, a, c} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by simp
        rw [hfin, mem_convexHull_finset_iff]
        have himg : ({flip pL, flip pR, flip a, flip c} : Finset (ℝ × ℝ)) =
            ({pL, pR, a, c} : Finset (ℝ × ℝ)).image flip := by simp
        have hflip_inj : Function.Injective flip := fun x y h =>
          Prod.ext (by simpa [flip] using congrArg Prod.fst h)
            (by have := congrArg Prod.snd h; dsimp [flip] at this; linarith)
        rw [himg] at hw0 hw1 hsum
        refine ⟨fun x => w (flip x), ?_, ?_, ?_⟩
        · intro x hx; exact hw0 (flip x) (Finset.mem_image_of_mem flip hx)
        · rw [Finset.sum_image (fun x _ y _ h => hflip_inj h)] at hw1; exact hw1
        · rw [Finset.sum_image (fun x _ y _ h => hflip_inj h)] at hsum
          apply Prod.ext
          · have := congrArg Prod.fst hsum
            rw [Prod.fst_sum] at this ⊢
            simpa [flip, smul_eq_mul] using this
          · have := congrArg Prod.snd hsum
            rw [Prod.snd_sum] at this ⊢
            simp only [flip, Prod.smul_snd, smul_eq_mul, mul_neg, Finset.sum_neg_distrib] at this
            simpa [smul_eq_mul] using congrArg Neg.neg this
      apply hconv b (hDsub hbD)
      refine convexHull_mono ?_ hmem4'
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [Finset.mem_coe, Finset.mem_erase]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hb_neL.symm, hpL⟩
      · exact ⟨hb_neR.symm, hpR⟩
      · exact ⟨fun h => by rw [h] at hab; exact lt_irrefl _ hab, hDsub haD⟩
      · exact ⟨fun h => by rw [h] at hbc; exact lt_irrefl _ hbc, hDsub hcD⟩
    · exact hgt
  refine ⟨U, D, hUcap, hDcup,
    fun p hp => hUsub (sortByX_mem.mp hp),
    fun p hp => hDsub (sortByX_mem.mp hp),
    ⟨pR, hpR, sortByX_mem.mpr (by simp [Dset]), hmaxR⟩,
    by rw [sortByX_length, hUcard]; omega,
    by rw [sortByX_length, hDcard]; omega,
    by rw [sortByX_length, sortByX_length, hUcard, hDcard]; omega⟩

/-! ### 2. Universal Erdős–Tuza–Valtr (1996) Lower-Bound Block Construction -/

/-- Concave-arc block gluing step: given a finite left configuration `P` (with no `k`-gon,
no `a`-cap, no `b`-cup, where `a ≥ 2, b ≥ 3`) and a right block `B` (`NoCap B (a + 1)`,
`NoCup B (b - 1)`), placing `B` far to the right and steeply below `P` (steeper than every
pair slope in `P` and `B`) produces `P ∪ B'` with:
- `(P ∪ B').card = P.card + B.card`,
- `NoConvexKGon (P ∪ B') k`,
- `NoCap (P ∪ B') (a + 1)`,
- `NoCup (P ∪ B') b` (whenever `a + b - 2 = k`, i.e., `a + (b - 1) - 1 = k`)!

More generally, we maintain the exact ETV inductive invariant on `j + 1` blocks indexed by
`i ∈ [i0, i0 + j]`:
- `P.card = ∑ i ∈ Finset.Icc i0 (i0 + j), Nat.choose (k - 2) i`
- `NoCap P (i0 + j + 2)` (every cap has length `≤ i0 + j + 1`)
- `NoCup P (k - i0)` (every cup has length `≤ k - i0 - 1`)
- `NoConvexKGon P k`! -/
lemma etv_concave_glue {k i0 j : ℕ} {P B : Finset (ℝ × ℝ)}
    (hk : 4 ≤ k) (hhi : i0 + j + 2 ≤ k)
    (hPxd : XDistinct P) (hPgp : NoThreeCollinear P)
    (hPcap : NoCap P (i0 + j + 2)) (hPcup : NoCup P (k - i0)) (hPgon : NoConvexKGon P k)
    (hBxd : XDistinct B) (hBgp : NoThreeCollinear B)
    (hBcap : NoCap B (i0 + j + 3)) (hBcup : NoCup B (k - (i0 + j + 1))) :
    ∃ Q : Finset (ℝ × ℝ),
      Q.card = P.card + B.card ∧
      XDistinct Q ∧ NoThreeCollinear Q ∧
      NoCap Q (i0 + j + 3) ∧ NoCup Q (k - i0) ∧ NoConvexKGon Q k := by
  rcases exists_slope_bound (P := P) with ⟨MP, hMP0, hMP⟩
  rcases exists_slope_bound (P := B) with ⟨MB, hMB0, hMB⟩
  rcases exists_coord_bounds (P := P) with ⟨BP, hBP0, hBP⟩
  rcases exists_coord_bounds (P := B) with ⟨BB, hBB0, hBB⟩
  let M : ℝ := max MP MB
  have hM0 : 0 < M := lt_of_lt_of_le hMP0 (le_max_left _ _)
  let dx : ℝ := BP + BB + 1
  let dy : ℝ := -(M * (2 * BP + 2 * BB + 2) + BP + BB + 1)
  let shift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + dx, p.2 + dy)
  have hshift_inj : Function.Injective shift := fun p q h =>
    Prod.ext (by have := congrArg Prod.fst h; dsimp [shift] at this; linarith)
             (by have := congrArg Prod.snd h; dsimp [shift] at this; linarith)
  let B' : Finset (ℝ × ℝ) := B.image shift
  have hsep_x : ∀ p ∈ P, ∀ q ∈ B', p.1 < q.1 := by
    intro p hp q hq
    rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
    have hpB := (abs_le.mp (hBP p hp).1).2
    have hqB := (abs_le.mp (hBB q0 hq0).1).1
    dsimp [shift, dx]; linarith
  have hcross_slope : ∀ p ∈ P, ∀ q ∈ B', slope p q < -M := by
    intro p hp q hq
    rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
    have hpx := abs_le.mp (hBP p hp).1
    have hpy := abs_le.mp (hBP p hp).2
    have hqx := abs_le.mp (hBB q0 hq0).1
    have hqy := abs_le.mp (hBB q0 hq0).2
    have hdx_pos : 0 < (q0.1 + dx) - p.1 := by dsimp [dx]; linarith
    have hdx_le : (q0.1 + dx) - p.1 ≤ 2 * BP + 2 * BB + 2 := by dsimp [dx]; linarith
    rw [slope, div_lt_iff₀ hdx_pos]
    dsimp only [shift, dy]
    nlinarith
  have hP_slope : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → -M < slope p q := by
    intro p hp q hq hlt
    have h1 := (abs_lt.mp (hMP p hp q hq hlt)).1
    linarith [le_max_left MP MB]
  have hB'_slope : ∀ p ∈ B', ∀ q ∈ B', p.1 < q.1 → -M < slope p q := by
    intro p hp q hq hlt
    rcases Finset.mem_image.mp hp with ⟨p0, hp0, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
    have hlt0 : p0.1 < q0.1 := by dsimp [shift] at hlt; linarith
    have hseq : slope (shift p0) (shift q0) = slope p0 q0 := by unfold slope shift; ring_nf
    rw [hseq]
    have h1 := (abs_lt.mp (hMB p0 hp0 q0 hq0 hlt0)).1
    linarith [le_max_right MP MB]
  -- Cross triple signs (opposite of W(a, b) because dy < 0!):
  -- p, q ∈ P, r ∈ B' => slope(p, q) > -M > slope(q, r) => orient2d p q r < 0 (CAP turn!)
  -- p ∈ P, q, r ∈ B' => slope(p, q) < -M < slope(q, r) => orient2d p q r > 0 (CUP turn!)
  have horient_PPR : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ B', p.1 < q.1 → orient2d p q r < 0 := by
    intro p hp q hq r hr hpq
    rw [orient2d_neg_iff_slope_gt hpq (hsep_x q hq r hr)]
    exact lt_trans (hcross_slope q hq r hr) (hP_slope p hp q hq hpq)
  have horient_PRR : ∀ p ∈ P, ∀ q ∈ B', ∀ r ∈ B', q.1 < r.1 → 0 < orient2d p q r := by
    intro p hp q hq r hr hqr
    rw [orient2d_pos_iff_slope_lt (hsep_x p hp q hq) hqr]
    exact lt_trans (hcross_slope p hp q hq) (hB'_slope q hq r hr hqr)
  have hdisj : Disjoint P B' := by
    rw [Finset.disjoint_left]; intro p hpP hpB; exact lt_irrefl _ (hsep_x p hpP p hpB)
  let Q : Finset (ℝ × ℝ) := P ∪ B'
  have hQcard : Q.card = P.card + B.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hshift_inj]
  have hQxd : XDistinct Q := by
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hpP | hpB <;>
      rcases Finset.mem_union.mp hq with hqP | hqB
    · exact hPxd p hpP q hqP hpq
    · exact ne_of_lt (hsep_x p hpP q hqB)
    · exact ne_of_gt (hsep_x q hqP p hpB)
    · rcases Finset.mem_image.mp hpB with ⟨p0, hp0, rfl⟩
      rcases Finset.mem_image.mp hqB with ⟨q0, hq0, rfl⟩
      have h := hBxd p0 hp0 q0 hq0 (fun h => hpq (congrArg shift h))
      dsimp [shift]; intro heq; exact h (by linarith)
  have hQgp : NoThreeCollinear Q := by
    have hord : ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, p.1 < q.1 → q.1 < r.1 → orient2d p q r ≠ 0 := by
      intro p hp q hq r hr hpq hqr
      rcases Finset.mem_union.mp hp with hpP | hpB <;>
        rcases Finset.mem_union.mp hq with hqP | hqB <;>
        rcases Finset.mem_union.mp hr with hrP | hrB
      · exact hPgp p hpP q hqP r hrP (by intro h; rw [h] at hpq; exact lt_irrefl _ hpq)
          (by intro h; rw [h] at hpq; linarith) (by intro h; rw [h] at hqr; exact lt_irrefl _ hqr)
      · exact ne_of_lt (horient_PPR p hpP q hqP r hrB hpq)
      · exact absurd (hsep_x r hrP q hqB) (not_lt.mpr (le_of_lt hqr))
      · exact ne_of_gt (horient_PRR p hpP q hqB r hrB hqr)
      · exact absurd (hsep_x q hqP p hpB) (not_lt.mpr (le_of_lt hpq))
      · exact absurd (hsep_x q hqP p hpB) (not_lt.mpr (le_of_lt hpq))
      · exact absurd (hsep_x r hrP q hqB) (not_lt.mpr (le_of_lt hqr))
      · rcases Finset.mem_image.mp hpB with ⟨p0, hp0, rfl⟩
        rcases Finset.mem_image.mp hqB with ⟨q0, hq0, rfl⟩
        rcases Finset.mem_image.mp hrB with ⟨r0, hr0, rfl⟩
        have heq : orient2d (shift p0) (shift q0) (shift r0) = orient2d p0 q0 r0 := by
          unfold orient2d shift; ring
        rw [heq]
        exact hBgp p0 hp0 q0 hq0 r0 hr0
          (by intro h; subst h; dsimp [shift] at hpq; linarith)
          (by intro h; subst h; dsimp [shift] at hpq hqr; linarith)
          (by intro h; subst h; dsimp [shift] at hqr; linarith)
    intro p hp q hq r hr hpq hpr hqr
    rcases lt_or_gt_of_ne (hQxd p hp q hq hpq) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hQxd q hq r hr hqr) with h2 | h2 <;>
      rcases lt_or_gt_of_ne (hQxd p hp r hr hpr) with h3 | h3
    · exact hord p hp q hq r hr h1 h2
    · linarith
    · rw [orient2d_swap23]; exact neg_ne_zero.mpr (hord p hp r hr q hq h3 h2)
    · have : orient2d p q r = orient2d r p q := by unfold orient2d; ring
      rw [this]; exact hord r hr p hp q hq h3 h1
    · rw [orient2d_swap12]; exact neg_ne_zero.mpr (hord q hq p hp r hr h1 h3)
    · have : orient2d p q r = orient2d q r p := by unfold orient2d; ring
      rw [this]; exact hord q hq r hr p hp h2 h3
    · linarith
    · have : orient2d p q r = -orient2d r q p := by unfold orient2d; ring
      rw [this]; exact neg_ne_zero.mpr (hord r hr q hq p hp h2 h1)
  let unshift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - dx, p.2 - dy)
  -- Helper: any cap in Q has at most 1 element in B' if it meets P, so length <= i0 + j + 2.
  have hQcap : NoCap Q (i0 + j + 3) := by
    intro M hMlen hMQ hMcap
    have hM0 : M[0]'(by omega) ∈ Q := hMQ _ (List.getElem_mem _)
    rcases Finset.mem_union.mp hM0 with h0P | h0B
    · -- At most 1 element of M is in B' (else PRR gives orient > 0!), so M.take (i0 + j + 2) ⊆ P!
      have hall_init : ∀ t : ℕ, (ht : t + 1 < M.length) → M[t]'(by omega) ∈ P := by
        intro t ht
        rcases Finset.mem_union.mp (hMQ _ (List.getElem_mem (by omega : t < M.length))) with hP | hB
        · exact hP
        · exfalso
          have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h => by subst h; exact Finset.disjoint_left.mp hdisj h0P hB)
          have hnext_B : M[t + 1]'ht ∈ B' := by
            rcases Finset.mem_union.mp (hMQ _ (List.getElem_mem ht)) with h1P | h1B
            · exact absurd (hsep_x _ h1P _ hB) (not_lt.mpr (le_of_lt (hMcap.1 t ht)))
            · exact h1B
          have hpos := horient_PRR (M[0]'(by omega)) h0P (M[t]'(by omega)) hB (M[t + 1]'ht) hnext_B (hMcap.1 t ht)
          have hneg := isCap_orient_neg hMcap ht0 (by omega) ht
          linarith
      apply hPcap (M.take (i0 + j + 2)) (by simp [hMlen])
      · intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
        simp only [List.length_take, hMlen] at ht
        simpa [List.getElem_take] using hall_init t (by omega)
      · exact ⟨fun t ht => by simp only [List.length_take, hMlen] at ht; simpa [List.getElem_take] using hMcap.1 t (by omega),
               fun t ht => by simp only [List.length_take, hMlen] at ht; simpa [List.getElem_take] using hMcap.2 t (by omega)⟩
    · -- All elements of M lie in B' -> unshift contradicts hBcap!
      have hall_B : ∀ p ∈ M, p ∈ B' := by
        intro p hp
        rcases List.mem_iff_getElem.mp hp with ⟨t, ht, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0; exact h0B
        · rcases Finset.mem_union.mp (hMQ _ (List.getElem_mem ht)) with hP | hB
          · exact absurd (hsep_x _ hP _ h0B)
              (not_lt.mpr (le_of_lt (list_x_strictMono hMcap.1 (Nat.pos_of_ne_zero ht0) ht)))
          · exact hB
      apply hBcap (M.map unshift) (by simp [hMlen])
      · intro x hx
        rcases List.mem_map.mp hx with ⟨p, hpM, rfl⟩
        rcases Finset.mem_image.mp (hall_B p hpM) with ⟨p0, hp0, rfl⟩
        simpa [unshift, shift] using hp0
      · exact ⟨fun t ht => by
            simp only [List.length_map] at ht
            have h := hMcap.1 t ht; simp only [List.getElem_map, unshift]; linarith,
          fun t ht => by
            simp only [List.length_map] at ht
            have h := hMcap.2 t ht; simp only [List.getElem_map, unshift, orient2d]
            unfold orient2d at h; linarith⟩
  -- Helper: any cup in Q touching B' has at most 1 element in P (else PPR gives orient < 0!),
  -- so its drop 1 lies in B' -> length <= (k - (i0 + j + 1) - 1) + 1 = k - (i0 + j + 1) <= k - i0 - 1!
  have hcup_tail_B : ∀ C : List (ℝ × ℝ), (∀ x ∈ C, x ∈ Q) → IsCup C →
      (∃ x ∈ C, x ∈ B') → C.length ≤ k - (i0 + j + 1) := by
    intro C hCQ hCcup ⟨xB, hxBC, hxB⟩
    by_contra hgt
    push Not at hgt
    have hClen2 : 2 ≤ C.length := by omega
    have hClast : C[C.length - 1]'(by omega) ∈ B' := by
      rcases List.mem_iff_getElem.mp hxBC with ⟨t, ht, rfl⟩
      by_cases hlast : t = C.length - 1
      · subst hlast; exact hxB
      · rcases Finset.mem_union.mp (hCQ _ (List.getElem_mem (by omega : C.length - 1 < C.length))) with hP | hB
        · exact absurd (hsep_x _ hP _ hxB)
            (not_lt.mpr (le_of_lt (list_x_strictMono hCcup.1 (by omega) (by omega))))
        · exact hB
    have hall_tail : ∀ t : ℕ, 1 ≤ t → (ht : t < C.length) → C[t]'ht ∈ B' := by
      intro t ht1 ht
      rcases Finset.mem_union.mp (hCQ _ (List.getElem_mem ht)) with hP | hB
      · exfalso
        have hprev_P : C[t - 1]'(by omega) ∈ P := by
          rcases Finset.mem_union.mp (hCQ _ (List.getElem_mem (by omega : t - 1 < C.length))) with h1P | h1B
          · exact h1P
          · exact absurd (hsep_x _ hP _ h1B)
              (not_lt.mpr (le_of_lt (list_x_strictMono hCcup.1 (by omega) ht)))
        have ht_lt : t < C.length - 1 := by
          by_contra hge
          have heq : t = C.length - 1 := by omega
          subst heq; exact Finset.disjoint_left.mp hdisj hP hClast
        have hneg := horient_PPR (C[t - 1]'(by omega)) hprev_P (C[t]'ht) hP
          (C[C.length - 1]'(by omega)) hClast (list_x_strictMono hCcup.1 (by omega) ht)
        have hpos := isCup_orient_pos hCcup (i := t - 1) (j := t) (k := C.length - 1)
          (by omega) ht_lt (by omega)
        linarith
      · exact hB
    -- Check if C[0] ∈ B' or C[0] ∈ P:
    -- Even simpler: C.drop 1 has length >= k - (i0 + j + 1) and lies entirely in B'!
    -- Take first (k - (i0 + j + 1)) elements of C.drop 1 -> cup of length k - (i0 + j + 1) in B'!
    let target := k - (i0 + j + 1)
    let Csub := (C.drop 1).take target
    apply hBcup (Csub.map unshift) (by simp [Csub, target]; omega)
    · intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rcases List.mem_iff_getElem.mp hp with ⟨t, ht, rfl⟩
      simp only [Csub, List.length_take, List.length_drop] at ht
      have htC : 1 + t < C.length := by omega
      have hR : C[1 + t]'htC ∈ B' := hall_tail (1 + t) (by omega) htC
      simp only [Csub, List.getElem_take, List.getElem_drop]
      rcases Finset.mem_image.mp hR with ⟨p0, hp0, heq⟩
      rw [← heq]; simpa [unshift, shift] using hp0
    · constructor
      · intro t ht
        simp only [List.length_map, Csub, List.length_take, List.length_drop] at ht
        have h := hCcup.1 (1 + t) (by omega)
        simp only [List.getElem_map, Csub, List.getElem_take, List.getElem_drop, unshift]
        simpa [show 1 + (t + 1) = 1 + t + 1 by omega] using
          (by linarith : (C[1 + t]'(by omega)).1 - dx < (C[1 + t + 1]'(by omega)).1 - dx)
      · intro t ht
        simp only [List.length_map, Csub, List.length_take, List.length_drop] at ht
        have h := hCcup.2 (1 + t) (by omega)
        simp only [List.getElem_map, Csub, List.getElem_take, List.getElem_drop, unshift, orient2d]
        unfold orient2d at h
        have h1 : 1 + (t + 1) = 1 + t + 1 := by omega
        have h2 : 1 + (t + 2) = 1 + t + 2 := by omega
        simp only [h1, h2]
        linarith
  have hQcup : NoCup Q (k - i0) := by
    intro C hClen hCQ hCcup
    by_cases hB : ∃ x ∈ C, x ∈ B'
    · have hle := hcup_tail_B C hCQ hCcup hB
      omega
    · push Not at hB
      apply hPcup C hClen
      · intro x hx
        rcases Finset.mem_union.mp (hCQ x hx) with hP | hB'
        · exact hP
        · exact absurd hB' (hB x hx)
      · exact hCcup
  have hQgon : NoConvexKGon Q k := by
    intro S hSQ hScard hSconv
    -- Case 1: S ⊆ P -> contradicts hPgon!
    -- Case 2: S meets B' -> decompose S into upper cap U and lower cup D (U.length + D.length = k + 2):
    --   - U has length <= i0 + j + 2 (by hQcap, since NoCap Q (i0 + j + 3))
    --   - D contains the rightmost point of S (which lies in B'!), so D meets B' ->
    --     D.length <= k - (i0 + j + 1) by hcup_tail_B!
    --   - Wait: if S ⊆ B', then D.length <= k - (i0 + j + 1) - 1 (by hBcup on D!), while U.length <= i0 + j + 2,
    --     so U.length + D.length <= k + 1 < k + 2!
    --   - If S meets BOTH P and B', wait: U.length <= i0 + j + 2, D.length <= k - (i0 + j + 1),
    --     sum <= k + 1 < k + 2!! BOTH CASES GIVE U.length + D.length <= k + 1 < k + 2!!
    by_cases hSB : ∃ x ∈ S, x ∈ B'
    · rcases convex_gon_cap_cup_decomp (by omega : 2 ≤ S.card)
        (fun p hp q hq => hQxd p (hSQ hp) q (hSQ hq))
        (fun p hp q hq r hr => hQgp p (hSQ hp) q (hSQ hq) r (hSQ hr))
        hSconv with ⟨U, D, hUcap, hDcup, hUS, hDS, ⟨pR, hpRS, hpRD, hpRmax⟩, _, _, hlen_sum⟩
      have hUle : U.length ≤ i0 + j + 2 := by
        by_contra hgt
        push Not at hgt
        apply hQcap (U.take (i0 + j + 3)) (by simp; omega)
        · intro x hx; exact hSQ (hUS x (List.mem_of_mem_take hx))
        · exact ⟨fun t ht => by simp only [List.length_take] at ht; simpa [List.getElem_take] using hUcap.1 t (by omega),
                 fun t ht => by simp only [List.length_take] at ht; simpa [List.getElem_take] using hUcap.2 t (by omega)⟩
      have hpR_B : pR ∈ B' := by
        rcases hSB with ⟨xB, hxBS, hxB⟩
        rcases Finset.mem_union.mp (hSQ hpRS) with hP | hB
        · exfalso
          have h1 := hsep_x pR hP xB hxB
          have h2 := hpRmax xB hxBS
          linarith
        · exact hB
      have hDle : D.length ≤ k - (i0 + j + 1) :=
        hcup_tail_B D (fun x hx => hSQ (hDS x hx)) hDcup ⟨pR, hpRD, hpR_B⟩
      omega
    · push Not at hSB
      apply hPgon S ?_ hScard hSconv
      intro x hx
      rcases Finset.mem_union.mp (hSQ hx) with hP | hB
      · exact hP
      · exact absurd hB (hSB x hx)
  exact ⟨Q, hQcard, hQxd, hQgp, hQcap, hQcup, hQgon⟩

/-- **Universal Erdős–Tuza–Valtr (1996) Lower-Bound Construction in `ℝ²`:**
For all `k ≥ 4`, `2 ≤ a ≤ k`, `2 ≤ b ≤ k`, and `k + 2 ≤ a + b`, there exists an
`x`-distinct general-position finite planar set `P ⊂ ℝ²` of exact cardinality
`∑ i ∈ Finset.Icc (k - b) (a - 2), Nat.choose (k - 2) i` with `NoConvexKGon P k`,
`NoCap P a`, and `NoCup P b`. -/
theorem etv_lower_bound {k a b : ℕ}
    (hk : 4 ≤ k) (ha1 : 2 ≤ a) (ha2 : a ≤ k) (hb1 : 2 ≤ b) (hb2 : b ≤ k) (hab : k + 2 ≤ a + b) :
    ∃ P : Finset (ℝ × ℝ),
      P.card = ∑ i ∈ Finset.Icc (k - b) (a - 2), Nat.choose (k - 2) i ∧
      XDistinct P ∧ NoThreeCollinear P ∧ NoConvexKGon P k ∧ NoCap P a ∧ NoCup P b := by
  -- Induct on j = (a - 2) - (k - b) with i0 = k - b fixed.
  let _ := hb1
  set i0 := k - b
  have hi0_le : i0 ≤ a - 2 := by omega
  have hmain : ∀ j : ℕ, i0 + j + 2 ≤ k →
      ∃ P : Finset (ℝ × ℝ),
        P.card = ∑ i ∈ Finset.Icc i0 (i0 + j), Nat.choose (k - 2) i ∧
        XDistinct P ∧ NoThreeCollinear P ∧ NoConvexKGon P k ∧
        NoCap P (i0 + j + 2) ∧ NoCup P (k - i0) := by
    intro j
    induction j with
    | zero =>
      intro hhi
      rcases erdos_szekeres_cup_cap_sharp (a := k - i0) (b := i0 + 2) (by omega) (by omega) with
        ⟨B, hBcard, hBxd, hBgp, hBcup, hBcap⟩
      have hcard_eq : B.card = ∑ i ∈ Finset.Icc i0 (i0 + 0), Nat.choose (k - 2) i := by
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
        rw [hBcard]
        have h1 : k - i0 + (i0 + 2) - 4 = k - 2 := by omega
        have h2 : k - i0 - 2 = (k - 2) - i0 := by omega
        rw [h1, h2, Nat.choose_symm (by omega)]
      have hBgon : NoConvexKGon B k := by
        intro S hSB hScard hSconv
        rcases convex_gon_cap_cup_decomp (by omega : 2 ≤ S.card)
          (fun p hp q hq => hBxd p (hSB hp) q (hSB hq))
          (fun p hp q hq r hr => hBgp p (hSB hp) q (hSB hq) r (hSB hr))
          hSconv with ⟨U, D, hUcap, hDcup, hUS, hDS, _, _, _, hlen_sum⟩
        have hUle : U.length ≤ i0 + 1 := by
          by_contra hgt; push Not at hgt
          apply hBcap (U.take (i0 + 2)) (by simp; omega)
          · intro x hx; exact hSB (hUS x (List.mem_of_mem_take hx))
          · exact ⟨fun t ht => by simp only [List.length_take] at ht; simpa [List.getElem_take] using hUcap.1 t (by omega),
                   fun t ht => by simp only [List.length_take] at ht; simpa [List.getElem_take] using hUcap.2 t (by omega)⟩
        have hDle : D.length ≤ k - i0 - 1 := by
          by_contra hgt; push Not at hgt
          apply hBcup (D.take (k - i0)) (by simp; omega)
          · intro x hx; exact hSB (hDS x (List.mem_of_mem_take hx))
          · exact ⟨fun t ht => by simp only [List.length_take] at ht; simpa [List.getElem_take] using hDcup.1 t (by omega),
                   fun t ht => by simp only [List.length_take] at ht; simpa [List.getElem_take] using hDcup.2 t (by omega)⟩
        omega
      exact ⟨B, hcard_eq, hBxd, hBgp, hBgon, by simpa using hBcap, hBcup⟩
    | succ j ih =>
      intro hhi
      rcases ih (by omega) with ⟨P, hPcard, hPxd, hPgp, hPgon, hPcap, hPcup⟩
      rcases erdos_szekeres_cup_cap_sharp (a := k - (i0 + j + 1)) (b := i0 + j + 3)
        (by omega) (by omega) with ⟨B, hBcard, hBxd, hBgp, hBcup, hBcap⟩
      have hBcard' : B.card = Nat.choose (k - 2) (i0 + j + 1) := by
        rw [hBcard]
        have h1 : k - (i0 + j + 1) + (i0 + j + 3) - 4 = k - 2 := by omega
        have h2 : k - (i0 + j + 1) - 2 = (k - 2) - (i0 + j + 1) := by omega
        rw [h1, h2, Nat.choose_symm (by omega)]
      rcases etv_concave_glue hk (by omega) hPxd hPgp hPcap hPcup hPgon
        hBxd hBgp hBcap hBcup with ⟨Q, hQcard, hQxd, hQgp, hQcap, hQcup, hQgon⟩
      have hsum_eq : ∑ i ∈ Finset.Icc i0 (i0 + (j + 1)), Nat.choose (k - 2) i =
          (∑ i ∈ Finset.Icc i0 (i0 + j), Nat.choose (k - 2) i) + Nat.choose (k - 2) (i0 + j + 1) := by
        have hsplit : Finset.Icc i0 (i0 + (j + 1)) =
            insert (i0 + j + 1) (Finset.Icc i0 (i0 + j)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      exact ⟨Q, by rw [hQcard, hPcard, hBcard', hsum_eq], hQxd, hQgp, hQgon,
        by simpa [add_assoc] using hQcap, hQcup⟩
  rcases hmain (a - 2 - i0) (by omega) with ⟨P, hPcard, hPxd, hPgp, hPgon, hPcap, hPcup⟩
  have h1 : i0 + (a - 2 - i0) = a - 2 := by omega
  have h2 : i0 + (a - 2 - i0) + 2 = a := by omega
  have h3 : k - i0 = b := by omega
  rw [h1] at hPcard
  rw [h2] at hPcap
  rw [h3] at hPcup
  exact ⟨P, hPcard, hPxd, hPgp, hPgon, hPcap, hPcup⟩

/-- **Prong 3 (Certified Erdős–Tuza–Valtr & Erdős–Szekeres Lower Bounds in `ℝ²`):**
Certifies `N(7, 5, 6) ≥ 25`, `N(7, 6, 7) ≥ 31`, `ES(6) ≥ 17` (`16` points), and
`ES(7) ≥ 33` (`32` points) unconditionally in `ℝ²`. -/
theorem prong3_etv_bounds :
    (∃ P : Finset (ℝ × ℝ), P.card = 25 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 7 ∧ NoCap P 5 ∧ NoCup P 6) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 31 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 7 ∧ NoCap P 6 ∧ NoCup P 7) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 16 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 6) ∧
    (∃ P : Finset (ℝ × ℝ), P.card = 32 ∧ XDistinct P ∧ NoThreeCollinear P ∧
      NoConvexKGon P 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases etv_lower_bound (k := 7) (a := 5) (b := 6) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) with ⟨P, hcard, h⟩
    have h25 : (∑ i ∈ Finset.Icc (7 - 6) (5 - 2), Nat.choose (7 - 2) i) = 25 := by decide
    exact ⟨P, hcard.trans h25, h⟩
  · rcases etv_lower_bound (k := 7) (a := 6) (b := 7) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) with ⟨P, hcard, h⟩
    have h31 : (∑ i ∈ Finset.Icc (7 - 7) (6 - 2), Nat.choose (7 - 2) i) = 31 := by decide
    exact ⟨P, hcard.trans h31, h⟩
  · rcases etv_lower_bound (k := 6) (a := 6) (b := 6) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) with ⟨P, hcard, hxd, hgp, hgon, _, _⟩
    have h16 : (∑ i ∈ Finset.Icc (6 - 6) (6 - 2), Nat.choose (6 - 2) i) = 16 := by decide
    exact ⟨P, hcard.trans h16, hxd, hgp, hgon⟩
  · rcases etv_lower_bound (k := 7) (a := 7) (b := 7) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) with ⟨P, hcard, hxd, hgp, hgon, _, _⟩
    have h32 : (∑ i ∈ Finset.Icc (7 - 7) (7 - 2), Nat.choose (7 - 2) i) = 32 := by decide
    exact ⟨P, hcard.trans h32, hxd, hgp, hgon⟩

end ErdosSzekeres33
