module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Defs
public import ErdosSzekeres33.ConvexLayers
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
# Prong 1 (Theorem 1.4) & Prong 3: Erdős–Szekeres Cup-Cap Theorem, Sharp Cup-Cap Walls
# (`W_{6,5}` at `35/36`, `W_{7,6}` at `126/127`), Erdős–Tuza–Valtr Lower Bounds
# (`N(7,5,6) ≥ 25`, `N(7,6,7) ≥ 31`), and Strong Valtr Cluster Elimination in `ℝ²`

Proves in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only;
items 1–3 are unconditional, while Theorem 1.4 in item 4 explicitly assumes the
adapted central-projection frame and outward-chain gluing hypotheses):

1. **Cup-Cap Geometry & Erdős–Szekeres (1935) Theorem (`erdos_szekeres_cup_cap`):**
   - Every `x`-monotone cup (resp. cap) is strictly convex (`InConvexPosition`).
   - Any `x`-distinct general-position finite set `P ⊂ ℝ²` with `NoCup P a` and `NoCap P b`
     satisfies `P.card ≤ Nat.choose (a + b - 4) (a - 2)` (`a, b ≥ 2`).
2. **Sharp Cup-Cap Construction (`erdos_szekeres_cup_cap_sharp` & `prong3_cup_cap_walls`):**
   - For all `a, b ≥ 2`, constructs an explicit `x`-distinct general-position set `W(a, b) ⊂ ℝ²`
     of size `Nat.choose (a + b - 4) (a - 2)` with `NoCup W a` and `NoCap W b`.
   - Instant Prong 3 corollaries: `W(6, 5)` has `35` points (yielding `33, 34, 35`-point sets
     with no `6`-cup and no `5`-cap, so the pure `(6-cup, 5-cap)` wall has max avoider `35`
     and forcing threshold `36`, i.e. `35/36`), and `W(7, 6)` has `126` points with no `7`-cup
     and no `6`-cap (so the pure `(7-cup, 6-cap)` wall has max avoider `126` and forcing
     threshold `127`, i.e. `126/127`; under the `1`-pole Tóth–Valtr central-projection
     convention, reserving one extreme pole shifts the pole-inclusive avoider/forcing counts
     by `+1` to `127/128`).
3. **Erdős–Tuza–Valtr (1996) Lower Bounds (`etv_lower_bound` & `prong3_etv_bounds`):**
   - For all `2 ≤ a ≤ k`, `2 ≤ b ≤ k`, `a + b ≥ k + 2`, constructs an `x`-distinct
     general-position set of size `∑ i ∈ Finset.Icc (k - b) (a - 2), Nat.choose (k - 2) i`
     with `NoConvexKGon P k`, `NoCap P a`, and `NoCup P b`.
   - Instant corollaries: `N(7, 5, 6) ≥ 25`, `N(7, 6, 7) ≥ 31`, `ES(6) ≥ 17` (`16` pts),
     and `ES(7) ≥ 33` (`32` pts).
4. **Theorem 1.4 (`thm1_4_strong_valtr_clusters`):**
   - Via orientation-preserving central projection `Φ̃(x, y) = (x / y, -1 / y)` and
     `erdos_szekeres_cup_cap`, proves that for any `7`-gon-free decomposition
     `P = ⋃_{t : Fin m} A t` into pairwise disjoint nonempty planar clusters **assuming**
     (i) every cluster `A t` of size `≥ 2` lies in an adapted central-projection frame
     `ValtrClusterInFrame (A t) (⋃_{s ≠ t} A s)` (`hframe`) and (ii) the outward-chain
     gluing inequality `∑ t, (C t).length ≤ 6` for every family of nonempty outward chains
     `C t` in `A t` (`hglue`, assumed rather than derived from planar mutual avoidance):
     (a) `m ≥ 4` with all `|A t| ≥ 2` is impossible;
     (b) `m = 3` with all `|A t| ≥ 2` forces `P.card ≤ 18 < 33`;
     (c) `m = 3` with one singleton and two clusters of size `≥ 2` forces `P.card ≤ 28 < 33`
         from the self-contained monotone cup-cap bound (under those explicit frame and
         gluing hypotheses, without importing Baek's 2025 refinement to `23`).
-/

@[expose] public section

namespace ErdosSzekeres33

/-! ### 1. Distinct `x`-Coordinates, Slope Ordering, and Convexity of Cups/Caps -/

/-- All distinct points in `P` have distinct `x`-coordinates. -/
def XDistinct (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1

lemma orient2d_eq_slope_diff (p q r : ℝ × ℝ) :
    orient2d p q r = (q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1) := by
  unfold orient2d; ring

lemma orient2d_pos_iff_slope_lt {p q r : ℝ × ℝ} (hpq : p.1 < q.1) (hqr : q.1 < r.1) :
    0 < orient2d p q r ↔ (q.2 - p.2) / (q.1 - p.1) < (r.2 - q.2) / (r.1 - q.1) := by
  have h1 : 0 < q.1 - p.1 := by linarith
  have h2 : 0 < r.1 - q.1 := by linarith
  rw [orient2d_eq_slope_diff, div_lt_div_iff₀ h1 h2]
  constructor <;> intro h <;> linarith

lemma orient2d_neg_iff_slope_gt {p q r : ℝ × ℝ} (hpq : p.1 < q.1) (hqr : q.1 < r.1) :
    orient2d p q r < 0 ↔ (r.2 - q.2) / (r.1 - q.1) < (q.2 - p.2) / (q.1 - p.1) := by
  have h1 : 0 < q.1 - p.1 := by linarith
  have h2 : 0 < r.1 - q.1 := by linarith
  rw [orient2d_eq_slope_diff, div_lt_div_iff₀ h2 h1]
  constructor <;> intro h <;> linarith

/-- Slope of segment `p → q`. -/
noncomputable def slope (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

lemma slope_mediant_bounds {p q r : ℝ × ℝ} (hpq : p.1 < q.1) (hqr : q.1 < r.1) :
    (slope p q < slope q r → slope p q < slope p r ∧ slope p r < slope q r) ∧
    (slope q r < slope p q → slope q r < slope p r ∧ slope p r < slope p q) := by
  have h1 : 0 < q.1 - p.1 := by linarith
  have h2 : 0 < r.1 - q.1 := by linarith
  have h3 : 0 < r.1 - p.1 := by linarith
  have hcomb : r.2 - p.2 = (q.2 - p.2) + (r.2 - q.2) := by ring
  have hcombx : r.1 - p.1 = (q.1 - p.1) + (r.1 - q.1) := by ring
  constructor
  · intro hlt
    have hmul : (q.2 - p.2) * (r.1 - q.1) < (r.2 - q.2) * (q.1 - p.1) :=
      (div_lt_div_iff₀ h1 h2).mp hlt
    constructor
    · rw [slope, slope, div_lt_div_iff₀ h1 h3]; nlinarith
    · rw [slope, slope, div_lt_div_iff₀ h3 h2]; nlinarith
  · intro hlt
    have hmul : (r.2 - q.2) * (q.1 - p.1) < (q.2 - p.2) * (r.1 - q.1) :=
      (div_lt_div_iff₀ h2 h1).mp hlt
    constructor
    · rw [slope, slope, div_lt_div_iff₀ h2 h3]; nlinarith
    · rw [slope, slope, div_lt_div_iff₀ h3 h1]; nlinarith

lemma list_x_strictMono {L : List (ℝ × ℝ)}
    (hx : ∀ i : ℕ, (h : i + 1 < L.length) → (L[i]'(by omega)).1 < (L[i + 1]'h).1)
    {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    (L[i]'(by omega)).1 < (L[j]'hj).1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h; exact hx i hj
    · exact lt_trans (ih (by omega) (by omega)) (hx j hj)

lemma list_nodup_of_x_strictMono {L : List (ℝ × ℝ)}
    (hx : ∀ i : ℕ, (h : i + 1 < L.length) → (L[i]'(by omega)).1 < (L[i + 1]'h).1) :
    L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := list_x_strictMono hx hlt j.isLt
    rw [hij] at this
    exact lt_irrefl _ this
  · have := list_x_strictMono hx hgt i.isLt
    rw [hij] at this
    exact lt_irrefl _ this

lemma isCup_slope_lt {L : List (ℝ × ℝ)} (hC : IsCup L)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    slope (L[i]'(by omega)) (L[j]'(by omega)) < slope (L[j]'(by omega)) (L[k]'hk) := by
  -- Induction on (j - i) + (k - j) via consecutive edges
  have hconsec : ∀ t : ℕ, (ht : t + 2 < L.length) →
      slope (L[t]'(by omega)) (L[t + 1]'(by omega)) < slope (L[t + 1]'(by omega)) (L[t + 2]'ht) := by
    intro t ht
    exact (orient2d_pos_iff_slope_lt (hC.1 t (by omega)) (hC.1 (t + 1) ht)).mp (hC.2 t ht)
  -- For any a < b, slope(L[a], L[b]) lies strictly between consecutive edge slopes [a..b-1].
  have hbounds : ∀ a b : ℕ, (hab : a < b) → (hb : b < L.length) →
      slope (L[a]'(by omega)) (L[a + 1]'(by omega)) ≤ slope (L[a]'(by omega)) (L[b]'hb) ∧
      slope (L[a]'(by omega)) (L[b]'hb) ≤ slope (L[b - 1]'(by omega)) (L[b]'hb) := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      have ih' := ih (by omega) (by omega)
      have hstep : slope (L[a]'(by omega)) (L[a + 1 + d]'(by omega)) <
          slope (L[a + 1 + d]'(by omega)) (L[a + 1 + (d + 1)]'hb) := by
        have hlt := hconsec (a + d) (by omega)
        have heq1 : a + d + 1 = a + 1 + d := by omega
        have heq2 : a + d + 2 = a + 1 + (d + 1) := by omega
        have hprev : slope (L[a]'(by omega)) (L[a + 1 + d]'(by omega)) ≤
            slope (L[a + d]'(by omega)) (L[a + 1 + d]'(by omega)) := by
          simpa [show a + 1 + d - 1 = a + d by omega] using ih'.2
        have hcon : slope (L[a + d]'(by omega)) (L[a + 1 + d]'(by omega)) <
            slope (L[a + 1 + d]'(by omega)) (L[a + 1 + (d + 1)]'hb) := by
          simpa [heq1, heq2] using hlt
        exact lt_of_le_of_lt hprev hcon
      have hmed := (slope_mediant_bounds (list_x_strictMono hC.1 (by omega) (by omega))
        (hC.1 (a + 1 + d) hb)).1 hstep
      exact ⟨le_trans ih'.1 (le_of_lt hmed.1), le_of_lt hmed.2⟩
  have h1 := (hbounds i j hij (by omega)).2
  have h2 := (hbounds j k hjk hk).1
  have hmid : slope (L[j - 1]'(by omega)) (L[j]'(by omega)) <
      slope (L[j]'(by omega)) (L[j + 1]'(by omega)) := by
    have := hconsec (j - 1) (by omega)
    simpa [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] using this
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le hmid h2)

lemma isCap_slope_gt {L : List (ℝ × ℝ)} (hC : IsCap L)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    slope (L[j]'(by omega)) (L[k]'hk) < slope (L[i]'(by omega)) (L[j]'(by omega)) := by
  -- Negate y-coordinates to convert cap to cup!
  let L' : List (ℝ × ℝ) := L.map (fun p => (p.1, -p.2))
  have hcup : IsCup L' := by
    constructor
    · intro t ht
      simp only [L', List.length_map] at ht
      simpa [L'] using hC.1 t ht
    · intro t ht
      simp only [L', List.length_map] at ht
      have hneg := hC.2 t ht
      simp only [L', List.getElem_map, orient2d]
      unfold orient2d at hneg
      linarith
  have hlt := isCup_slope_lt hcup hij hjk (by simpa [L'] using hk)
  simp only [L', List.getElem_map, slope] at hlt
  have h1 : (-L[j].2 - -L[i].2) / (L[j].1 - L[i].1) = -slope L[i] L[j] := by
    unfold slope; ring
  have h2 : (-L[k].2 - -L[j].2) / (L[k].1 - L[j].1) = -slope L[j] L[k] := by
    unfold slope; ring
  rw [h1, h2] at hlt
  linarith

lemma isCup_orient_pos {L : List (ℝ × ℝ)} (hC : IsCup L)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    0 < orient2d (L[i]'(by omega)) (L[j]'(by omega)) (L[k]'hk) :=
  (orient2d_pos_iff_slope_lt (list_x_strictMono hC.1 hij (by omega))
    (list_x_strictMono hC.1 hjk hk)).mpr (isCup_slope_lt hC hij hjk hk)

lemma isCap_orient_neg {L : List (ℝ × ℝ)} (hC : IsCap L)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    orient2d (L[i]'(by omega)) (L[j]'(by omega)) (L[k]'hk) < 0 :=
  (orient2d_neg_iff_slope_gt (list_x_strictMono hC.1 hij (by omega))
    (list_x_strictMono hC.1 hjk hk)).mpr (isCap_slope_gt hC hij hjk hk)

/-- Every cup `L` has `L.toFinset` in strictly convex position. -/
theorem isCup_inConvexPosition {L : List (ℝ × ℝ)} (hC : IsCup L) :
    InConvexPosition L.toFinset := by
  intro x hx hmem
  have hxL : x ∈ L := List.mem_toFinset.mp hx
  rcases List.mem_iff_getElem.mp hxL with ⟨idx, hidx, rfl⟩
  have hnd := list_nodup_of_x_strictMono hC.1
  rcases mem_convexHull_finset_iff.mp hmem with ⟨w, hw0, hw1, hsum⟩
  -- For idx = 0 or idx = L.length - 1, x-coordinate strictly separates L[idx] from L.erase L[idx].
  -- For 0 < idx < L.length - 1, line through L[idx-1] and L[idx+1] puts L[idx] strictly below
  -- and every other point of L strictly above or on it!
  by_cases h0 : idx = 0
  · subst h0
    have hlt_all : ∀ y ∈ L.toFinset.erase L[0], L[0].1 < y.1 := by
      intro y hy
      have hyL : y ∈ L := List.mem_toFinset.mp (Finset.mem_of_mem_erase hy)
      rcases List.mem_iff_getElem.mp hyL with ⟨j, hj, rfl⟩
      have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => by subst h; exact Finset.ne_of_mem_erase hy rfl)
      exact list_x_strictMono hC.1 hj0 hj
    have hfst : L[0].1 = ∑ y ∈ L.toFinset.erase L[0], w y * y.1 := by
      have := congrArg Prod.fst hsum
      rw [Prod.fst_sum] at this
      simpa [smul_eq_mul] using this.symm
    have hex : ∃ y ∈ L.toFinset.erase L[0], 0 < w y := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero (fun y hy => le_antisymm (hall y hy) (hw0 y hy))
      linarith
    have hgt : ∑ y ∈ L.toFinset.erase L[0], w y * L[0].1 < ∑ y ∈ L.toFinset.erase L[0], w y * y.1 := by
      apply Finset.sum_lt_sum
      · intro y hy; exact mul_le_mul_of_nonneg_left (le_of_lt (hlt_all y hy)) (hw0 y hy)
      · rcases hex with ⟨y₀, hy₀, hwy₀⟩
        exact ⟨y₀, hy₀, mul_lt_mul_of_pos_left (hlt_all y₀ hy₀) hwy₀⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hgt
    linarith
  · by_cases hlast : idx + 1 = L.length
    · have hgt_all : ∀ y ∈ L.toFinset.erase L[idx], y.1 < L[idx].1 := by
        intro y hy
        have hyL : y ∈ L := List.mem_toFinset.mp (Finset.mem_of_mem_erase hy)
        rcases List.mem_iff_getElem.mp hyL with ⟨j, hj, rfl⟩
        have hji : j < idx := lt_of_le_of_ne (by omega) (fun h => by subst h; exact Finset.ne_of_mem_erase hy rfl)
        exact list_x_strictMono hC.1 hji hidx
      have hfst : L[idx].1 = ∑ y ∈ L.toFinset.erase L[idx], w y * y.1 := by
        have := congrArg Prod.fst hsum
        rw [Prod.fst_sum] at this
        simpa [smul_eq_mul] using this.symm
      have hex : ∃ y ∈ L.toFinset.erase L[idx], 0 < w y := by
        by_contra hall; push Not at hall
        have := Finset.sum_eq_zero (fun y hy => le_antisymm (hall y hy) (hw0 y hy))
        linarith
      have hlt : ∑ y ∈ L.toFinset.erase L[idx], w y * y.1 < ∑ y ∈ L.toFinset.erase L[idx], w y * L[idx].1 := by
        apply Finset.sum_lt_sum
        · intro y hy; exact mul_le_mul_of_nonneg_left (le_of_lt (hgt_all y hy)) (hw0 y hy)
        · rcases hex with ⟨y₀, hy₀, hwy₀⟩
          exact ⟨y₀, hy₀, mul_lt_mul_of_pos_left (hgt_all y₀ hy₀) hwy₀⟩
      rw [← Finset.sum_mul, hw1, one_mul] at hlt
      linarith
    · -- Interior point: 0 < idx and idx + 1 < L.length.
      -- Take line from p = L[idx - 1] to q = L[idx + 1]:
      -- orient2d p q L[idx] = -orient2d L[idx-1] L[idx] L[idx+1] < 0,
      -- while for every j ≠ idx, orient2d p q L[j] ≥ 0!
      let p := L[idx - 1]'(by omega)
      let q := L[idx + 1]'(by omega)
      have hneg_x : orient2d p q L[idx] < 0 := by
        rw [orient2d_swap23]
        have hpos := isCup_orient_pos hC (i := idx - 1) (j := idx) (k := idx + 1) (by omega) (by omega) (by omega)
        linarith
      have hnn_rest : ∀ y ∈ L.toFinset.erase L[idx], 0 ≤ orient2d p q y := by
        intro y hy
        have hyL : y ∈ L := List.mem_toFinset.mp (Finset.mem_of_mem_erase hy)
        rcases List.mem_iff_getElem.mp hyL with ⟨j, hj, rfl⟩
        have hji : j ≠ idx := fun h => by subst h; exact Finset.ne_of_mem_erase hy rfl
        by_cases h1 : j = idx - 1
        · subst h1; simp [p, orient2d_self_left]
        · by_cases h2 : j = idx + 1
          · subst h2; simp [q, orient2d_self_right]
          · rcases lt_or_gt_of_ne (show j ≠ idx - 1 from h1) with hlt | hgt
            · have hpos := isCup_orient_pos hC (i := j) (j := idx - 1) (k := idx + 1) hlt (by omega) (by omega)
              have heq : orient2d p q L[j] = orient2d L[j] p q := by unfold orient2d; ring
              rw [heq]; exact le_of_lt hpos
            · have hjgt : idx + 1 < j := by omega
              exact le_of_lt (isCup_orient_pos hC (i := idx - 1) (j := idx + 1) (k := j) (by omega) hjgt hj)
      have hnn_x := orient2d_nonneg_of_mem_convexHull hmem hnn_rest
      linarith

/-- Every cap `L` has `L.toFinset` in strictly convex position. -/
theorem isCap_inConvexPosition {L : List (ℝ × ℝ)} (hC : IsCap L) :
    InConvexPosition L.toFinset := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
  have hf_inj : Function.Injective f := fun a b h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (by linarith)
  have hcup : IsCup (L.map f) := by
    constructor
    · intro i hi; simp only [List.length_map] at hi; simpa [f] using hC.1 i hi
    · intro i hi
      simp only [List.length_map] at hi
      have hneg := hC.2 i hi
      simp only [List.getElem_map, f, orient2d]
      unfold orient2d at hneg
      linarith
  have hconv := isCup_inConvexPosition hcup
  intro x hx hmem
  apply hconv (f x) (by rw [List.mem_toFinset]; exact List.mem_map_of_mem (List.mem_toFinset.mp hx))
  rcases mem_convexHull_finset_iff.mp hmem with ⟨w, hw0, hw1, hsum⟩
  rw [mem_convexHull_finset_iff]
  have himg : (L.map f).toFinset.erase (f x) = (L.toFinset.erase x).image f := by
    ext z
    simp only [Finset.mem_erase, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨hz, y, hyL, rfl⟩
      exact ⟨y, ⟨fun h => hz (congrArg f h), hyL⟩, rfl⟩
    · rintro ⟨y, ⟨hyx, hyL⟩, rfl⟩
      exact ⟨fun h => hyx (hf_inj h), y, hyL, rfl⟩
  rw [himg]
  refine ⟨fun z => w (z.1, -z.2), ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    simpa [f] using hw0 y hy
  · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    simpa [f] using hw1
  · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have h1 : (∑ y ∈ L.toFinset.erase x, w y • f y).1 = (f x).1 := by
      rw [Prod.fst_sum]
      have := congrArg Prod.fst hsum
      rw [Prod.fst_sum] at this
      simpa [f, smul_eq_mul] using this
    have h2 : (∑ y ∈ L.toFinset.erase x, w y • f y).2 = (f x).2 := by
      rw [Prod.snd_sum]
      have := congrArg Prod.snd hsum
      rw [Prod.snd_sum] at this
      simp only [f, Prod.smul_snd, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
      simpa [smul_eq_mul] using congrArg Neg.neg this
    have hwf : ∀ y : ℝ × ℝ, (fun z : ℝ × ℝ => w (z.1, -z.2)) (f y) = w y := fun y => by simp [f]
    simp_rw [hwf]
    exact Prod.ext h1 h2

/-! ### 2. Erdős–Szekeres (1935) Cup-Cap Upper Bound -/

/-- **Erdős–Szekeres (1935) Cup-Cap Theorem in `ℝ²`:**
Any `x`-distinct general-position finite set `P ⊂ ℝ²` with no `a`-cup and no `b`-cap
(`a, b ≥ 2`) satisfies `P.card ≤ Nat.choose (a + b - 4) (a - 2)`. -/
theorem erdos_szekeres_cup_cap {P : Finset (ℝ × ℝ)} {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hxd : XDistinct P) (hgp : NoThreeCollinear P)
    (hcup : NoCup P a) (hcap : NoCap P b) :
    P.card ≤ Nat.choose (a + b - 4) (a - 2) := by
  induction hn : a + b using Nat.strong_induction_on generalizing P a b with
  | h s ih =>
    by_cases ha2 : a = 2
    · subst ha2
      have hle1 : P.card ≤ 1 := by
        by_contra hgt
        rcases Finset.one_lt_card.mp (by omega : 1 < P.card) with ⟨p, hp, q, hq, hpq⟩
        rcases lt_or_gt_of_ne (hxd p hp q hq hpq) with hlt | hgt'
        · exact hcup [p, q] rfl (by simp [hp, hq]) ⟨fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hlt, fun i hi => by simp at hi⟩
        · exact hcup [q, p] rfl (by simp [hp, hq]) ⟨fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hgt', fun i hi => by simp at hi⟩
      simpa using hle1
    · by_cases hb2 : b = 2
      · subst hb2
        have hle1 : P.card ≤ 1 := by
          by_contra hgt
          rcases Finset.one_lt_card.mp (by omega : 1 < P.card) with ⟨p, hp, q, hq, hpq⟩
          rcases lt_or_gt_of_ne (hxd p hp q hq hpq) with hlt | hgt'
          · exact hcap [p, q] rfl (by simp [hp, hq]) ⟨fun i hi => by
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; exact hlt, fun i hi => by simp at hi⟩
          · exact hcap [q, p] rfl (by simp [hp, hq]) ⟨fun i hi => by
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; exact hgt', fun i hi => by simp at hi⟩
        have hch : Nat.choose (a + 2 - 4) (a - 2) = 1 := by
          rw [show a + 2 - 4 = a - 2 by omega, Nat.choose_self]
        rw [← hn, hch]
        omega
      · -- Inductive step: a >= 3 and b >= 3.
        have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        open Classical in
        let L : Finset (ℝ × ℝ) := P.filter (fun p =>
          ∃ C : List (ℝ × ℝ), C.length = a - 1 ∧ (∀ x ∈ C, x ∈ P) ∧ IsCup C ∧
            C.getLast? = some p)
        let R : Finset (ℝ × ℝ) := P \ L
        have hLsub : L ⊆ P := Finset.filter_subset _ _
        have hRsub : R ⊆ P := Finset.sdiff_subset
        have hcard_split : P.card = R.card + L.card :=
          (Finset.card_sdiff_add_card_eq_card hLsub).symm
        have hR_nocup : NoCup R (a - 1) := by
          intro C hClen hCR hCcup
          have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
          let p := C.getLast hCne
          have hpR : p ∈ R := hCR p (List.getLast_mem hCne)
          have hpP : p ∈ P := hRsub hpR
          have hpL : p ∈ L := by
            rw [Finset.mem_filter]
            exact ⟨hpP, C, hClen, fun x hx => hRsub (hCR x hx), hCcup, List.getLast?_eq_some_getLast hCne⟩
          exact (Finset.mem_sdiff.mp hpR).2 hpL
        have hL_nocap : NoCap L (b - 1) := by
          intro M hMlen hML hMcap
          have hMlen2 : 2 ≤ M.length := by omega
          let p := M[0]'(by omega)
          let q := M[1]'(by omega)
          have hpL : p ∈ L := hML p (List.getElem_mem _)
          rcases (Finset.mem_filter.mp hpL).2 with ⟨C, hClen, hCP, hCcup, hClast⟩
          have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hClast_val : C[C.length - 1]'(by omega) = p := by
            have := List.getLast?_eq_some_getLast hCne
            rw [hClast] at this
            have h1 := Option.some.inj this
            rw [← List.getLast_eq_getElem hCne, h1]
          let r := C[C.length - 2]'(by omega)
          have hrP : r ∈ P := hCP r (List.getElem_mem _)
          have hpP : p ∈ P := hLsub hpL
          have hqP : q ∈ P := hLsub (hML q (List.getElem_mem _))
          have hrp_x : r.1 < p.1 := by
            have := hCcup.1 (C.length - 2) (by omega)
            simpa [r, show C.length - 2 + 1 = C.length - 1 by omega, hClast_val] using this
          have hpq_x : p.1 < q.1 := hMcap.1 0 (by omega)
          have hne_rp : r ≠ p := fun h => by rw [h] at hrp_x; exact lt_irrefl _ hrp_x
          have hne_pq : p ≠ q := fun h => by rw [h] at hpq_x; exact lt_irrefl _ hpq_x
          have hne_rq : r ≠ q := fun h => by rw [h] at hrp_x; linarith
          have hnz : orient2d r p q ≠ 0 := hgp r hrP p hpP q hqP hne_rp hne_rq hne_pq
          rcases lt_or_gt_of_ne hnz with hlt | hgt
          · -- Prepend r to M to get a b-cap in P!
            apply hcap (r :: M) (by simp [hMlen]; omega)
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hxM
              · exact hrP
              · exact hLsub (hML x hxM)
            · constructor
              · intro i hi
                cases i with
                | zero => exact hrp_x
                | succ j => exact hMcap.1 j (by simpa using hi)
              · intro i hi
                cases i with
                | zero => exact hlt
                | succ j => exact hMcap.2 j (by simp only [List.length_cons] at hi; omega)
          · -- Append q to C to get an a-cup in P!
            apply hcup (C ++ [q]) (by simp [hClen]; omega)
            · intro x hx
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hxC | rfl
              · exact hCP x hxC
              · exact hqP
            · constructor
              · intro i hi
                simp only [List.length_append, List.length_singleton] at hi
                by_cases h1 : i + 1 < C.length
                · simp only [List.getElem_append_left (by omega : i < C.length),
                             List.getElem_append_left h1]
                  exact hCcup.1 i h1
                · have hi_eq : i = C.length - 1 := by omega
                  subst hi_eq
                  simp only [List.getElem_append_left (by omega : C.length - 1 < C.length),
                             List.getElem_append_right (by omega : C.length ≤ C.length - 1 + 1)]
                  simpa [hClast_val] using hpq_x
              · intro i hi
                simp only [List.length_append, List.length_singleton] at hi
                by_cases h1 : i + 2 < C.length
                · simp only [List.getElem_append_left (by omega : i < C.length),
                             List.getElem_append_left (by omega : i + 1 < C.length),
                             List.getElem_append_left h1]
                  exact hCcup.2 i h1
                · have hi_eq : i = C.length - 2 := by omega
                  subst hi_eq
                  simp only [List.getElem_append_left (by omega : C.length - 2 < C.length),
                             List.getElem_append_left (by omega : C.length - 2 + 1 < C.length),
                             List.getElem_append_right (by omega : C.length ≤ C.length - 2 + 2)]
                  simpa [r, show C.length - 2 + 1 = C.length - 1 by omega, hClast_val] using hgt
        have hR_le := ih (a - 1 + b) (by omega) (P := R) (a := a - 1) (b := b)
          (by omega) hb
          (fun p hp q hq => hxd p (hRsub hp) q (hRsub hq))
          (fun p hp q hq r hr => hgp p (hRsub hp) q (hRsub hq) r (hRsub hr))
          hR_nocup
          (fun M hMl hMR => hcap M hMl (fun x hx => hRsub (hMR x hx))) rfl
        have hL_le := ih (a + (b - 1)) (by omega) (P := L) (a := a) (b := b - 1)
          ha (by omega)
          (fun p hp q hq => hxd p (hLsub hp) q (hLsub hq))
          (fun p hp q hq r hr => hgp p (hLsub hp) q (hLsub hq) r (hLsub hr))
          (fun C hCl hCL => hcup C hCl (fun x hx => hLsub (hCL x hx)))
          hL_nocap rfl
        have hpascal : Nat.choose (a - 1 + b - 4) (a - 1 - 2) +
            Nat.choose (a + (b - 1) - 4) (a - 2) = Nat.choose (a + b - 4) (a - 2) := by
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
          have h1 : a' + 3 - 1 + (b' + 3) - 4 = a' + b' + 1 := by omega
          have h2 : a' + 3 - 1 - 2 = a' := by omega
          have h3 : a' + 3 + (b' + 3 - 1) - 4 = a' + b' + 1 := by omega
          have h4 : a' + 3 - 2 = a' + 1 := by omega
          have h5 : a' + 3 + (b' + 3) - 4 = a' + b' + 2 := by omega
          rw [h1, h2, h3, h4, h5]
          exact (Nat.choose_succ_succ (a' + b' + 1) a').symm
        rw [← hn]
        omega

/-! ### 3. Universal Sharp Cup-Cap Construction `W(a, b)` & ETV Lower Bounds `E(k, a, b)` -/

/-- Upper bound on absolute slopes of all distinct pairs in a finite `x`-distinct set. -/
lemma exists_slope_bound {P : Finset (ℝ × ℝ)} :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → |slope p q| < M := by
  let pairs := (P ×ˢ P).filter (fun pq => pq.1.1 < pq.2.1)
  by_cases hne : pairs.Nonempty
  · rcases Finset.exists_max_image pairs (fun pq => |slope pq.1 pq.2|) hne with ⟨pq0, _, hmax⟩
    refine ⟨max 1 (|slope pq0.1 pq0.2| + 1), by positivity, ?_⟩
    intro p hp q hq hlt
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩
    have := hmax (p, q) hmem
    linarith [le_max_right (1 : ℝ) (|slope pq0.1 pq0.2| + 1)]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro p hp q hq hlt
    exfalso
    exact hne ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩⟩

lemma exists_coord_bounds {P : Finset (ℝ × ℝ)} :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ P, |p.1| ≤ B ∧ |p.2| ≤ B := by
  by_cases hne : P.Nonempty
  · rcases Finset.exists_max_image P (fun p => max |p.1| |p.2|) hne with ⟨p0, _, hmax⟩
    refine ⟨max 1 (max |p0.1| |p0.2|), by positivity, ?_⟩
    intro p hp
    have h := hmax p hp
    have h1 := le_max_right (1 : ℝ) (max |p0.1| |p0.2|)
    exact ⟨le_trans (le_max_left _ _) (le_trans h h1), le_trans (le_max_right _ _) (le_trans h h1)⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro p hp; exact absurd ⟨p, hp⟩ hne

/-- **Prong 3 (Universal Erdős–Szekeres Cup-Cap Sharpness Construction `W(a, b)`):**
For all `a, b ≥ 2`, there exists a finite set `P ⊂ ℝ²` of exact cardinality
`Nat.choose (a + b - 4) (a - 2)` with distinct `x`-coordinates, `NoThreeCollinear P`,
`NoCup P a`, and `NoCap P b`. -/
theorem erdos_szekeres_cup_cap_sharp {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ P : Finset (ℝ × ℝ),
      P.card = Nat.choose (a + b - 4) (a - 2) ∧
      XDistinct P ∧ NoThreeCollinear P ∧ NoCup P a ∧ NoCap P b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases ha2 : a = 2
    · subst ha2
      refine ⟨{(0, 0)}, by simp, ?_, ?_, ?_, ?_⟩
      · intro p hp q hq hpq; simp at hp hq; exact absurd (hp.trans hq.symm) hpq
      · intro p hp q hq _ _ hpq _ _; simp at hp hq; exact absurd (hp.trans hq.symm) hpq
      · intro L hL hLP hcup
        have h0 := list_x_strictMono hcup.1 (i := 0) (j := 1) (by omega) (by omega)
        have hm0 : L[0]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
        have hm1 : L[1]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
        rw [hm0, hm1] at h0; exact lt_irrefl _ h0
      · intro L hL hLP hcap
        have h0 := list_x_strictMono hcap.1 (i := 0) (j := 1) (by omega) (by omega)
        have hm0 : L[0]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
        have hm1 : L[1]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
        rw [hm0, hm1] at h0; exact lt_irrefl _ h0
    · by_cases hb2 : b = 2
      · subst hb2
        have hch : Nat.choose (a + 2 - 4) (a - 2) = 1 := by
          rw [show a + 2 - 4 = a - 2 by omega, Nat.choose_self]
        refine ⟨{(0, 0)}, by rw [← hn, hch]; simp, ?_, ?_, ?_, ?_⟩
        · intro p hp q hq hpq; simp at hp hq; exact absurd (hp.trans hq.symm) hpq
        · intro p hp q hq _ _ hpq _ _; simp at hp hq; exact absurd (hp.trans hq.symm) hpq
        · intro L hL hLP hcup
          have h0 := list_x_strictMono hcup.1 (i := 0) (j := 1) (by omega) (by omega)
          have hm0 : L[0]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
          have hm1 : L[1]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
          rw [hm0, hm1] at h0; exact lt_irrefl _ h0
        · intro L hL hLP hcap
          have h0 := list_x_strictMono hcap.1 (i := 0) (j := 1) (by omega) (by omega)
          have hm0 : L[0]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
          have hm1 : L[1]'(by omega) = (0, 0) := Finset.mem_singleton.mp (hLP _ (List.getElem_mem _))
          rw [hm0, hm1] at h0; exact lt_irrefl _ h0
      · have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        rcases ih (a - 1 + b) (by omega) (a := a - 1) (b := b) (by omega) hb rfl with
          ⟨WL, hWL_card, hWL_xd, hWL_gp, hWL_cup, hWL_cap⟩
        rcases ih (a + (b - 1)) (by omega) (a := a) (b := b - 1) ha (by omega) rfl with
          ⟨WR, hWR_card, hWR_xd, hWR_gp, hWR_cup, hWR_cap⟩
        rcases exists_slope_bound (P := WL) with ⟨ML, hML0, hML⟩
        rcases exists_slope_bound (P := WR) with ⟨MR, hMR0, hMR⟩
        rcases exists_coord_bounds (P := WL) with ⟨BL, hBL0, hBL⟩
        rcases exists_coord_bounds (P := WR) with ⟨BR, hBR0, hBR⟩
        let M : ℝ := max ML MR
        have hM0 : 0 < M := lt_of_lt_of_le hML0 (le_max_left _ _)
        let dx : ℝ := BL + BR + 1
        let dy : ℝ := M * (2 * BL + 2 * BR + 2) + BL + BR + 1
        let shift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + dx, p.2 + dy)
        have hshift_inj : Function.Injective shift := fun p q h =>
          Prod.ext (by have := congrArg Prod.fst h; dsimp [shift] at this; linarith)
                   (by have := congrArg Prod.snd h; dsimp [shift] at this; linarith)
        let WR' : Finset (ℝ × ℝ) := WR.image shift
        have hsep_x : ∀ p ∈ WL, ∀ q ∈ WR', p.1 < q.1 := by
          intro p hp q hq
          rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
          have hpB := (abs_le.mp (hBL p hp).1).2
          have hqB := (abs_le.mp (hBR q0 hq0).1).1
          dsimp [shift, dx]; linarith
        have hcross_slope : ∀ p ∈ WL, ∀ q ∈ WR', M < slope p q := by
          intro p hp q hq
          rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
          have hpx := abs_le.mp (hBL p hp).1
          have hpy := abs_le.mp (hBL p hp).2
          have hqx := abs_le.mp (hBR q0 hq0).1
          have hqy := abs_le.mp (hBR q0 hq0).2
          have hdx_pos : 0 < (q0.1 + dx) - p.1 := by dsimp [dx]; linarith
          have hdx_le : (q0.1 + dx) - p.1 ≤ 2 * BL + 2 * BR + 2 := by dsimp [dx]; linarith
          rw [slope, lt_div_iff₀ hdx_pos]
          dsimp only [shift, dy]
          nlinarith
        have hWR'_slope : ∀ p ∈ WR', ∀ q ∈ WR', p.1 < q.1 → |slope p q| < M := by
          intro p hp q hq hlt
          rcases Finset.mem_image.mp hp with ⟨p0, hp0, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q0, hq0, rfl⟩
          have hlt0 : p0.1 < q0.1 := by dsimp [shift] at hlt; linarith
          have hseq : slope (shift p0) (shift q0) = slope p0 q0 := by
            unfold slope shift; ring_nf
          rw [hseq]
          exact lt_of_lt_of_le (hMR p0 hp0 q0 hq0 hlt0) (le_max_right _ _)
        have hWL_slope : ∀ p ∈ WL, ∀ q ∈ WL, p.1 < q.1 → |slope p q| < M := fun p hp q hq hlt =>
          lt_of_lt_of_le (hML p hp q hq hlt) (le_max_left _ _)
        have hdisj : Disjoint WL WR' := by
          rw [Finset.disjoint_left]
          intro p hpL hpR
          exact lt_irrefl _ (hsep_x p hpL p hpR)
        let P : Finset (ℝ × ℝ) := WL ∪ WR'
        have hPcard : P.card = Nat.choose (a + b - 4) (a - 2) := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hshift_inj,
              hWL_card, hWR_card]
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
          have h1 : a' + 3 - 1 + (b' + 3) - 4 = a' + b' + 1 := by omega
          have h2 : a' + 3 - 1 - 2 = a' := by omega
          have h3 : a' + 3 + (b' + 3 - 1) - 4 = a' + b' + 1 := by omega
          have h4 : a' + 3 - 2 = a' + 1 := by omega
          have h5 : a' + 3 + (b' + 3) - 4 = a' + b' + 2 := by omega
          rw [h1, h2, h3, h4, h5]
          exact (Nat.choose_succ_succ (a' + b' + 1) a').symm
        have hPxd : XDistinct P := by
          intro p hp q hq hpq
          rcases Finset.mem_union.mp hp with hpL | hpR <;>
            rcases Finset.mem_union.mp hq with hqL | hqR
          · exact hWL_xd p hpL q hqL hpq
          · exact ne_of_lt (hsep_x p hpL q hqR)
          · exact ne_of_gt (hsep_x q hqL p hpR)
          · rcases Finset.mem_image.mp hpR with ⟨p0, hp0, rfl⟩
            rcases Finset.mem_image.mp hqR with ⟨q0, hq0, rfl⟩
            have hne0 : p0 ≠ q0 := fun h => hpq (congrArg shift h)
            have h := hWR_xd p0 hp0 q0 hq0 hne0
            dsimp [shift]; intro heq; exact h (by linarith)
        have horient_LLR : ∀ p ∈ WL, ∀ q ∈ WL, ∀ r ∈ WR', p.1 < q.1 → 0 < orient2d p q r := by
          intro p hp q hq r hr hpq
          have hqr : q.1 < r.1 := hsep_x q hq r hr
          rw [orient2d_pos_iff_slope_lt hpq hqr]
          exact lt_trans (lt_of_le_of_lt (le_abs_self _) (hWL_slope p hp q hq hpq))
            (hcross_slope q hq r hr)
        have horient_LRR : ∀ p ∈ WL, ∀ q ∈ WR', ∀ r ∈ WR', q.1 < r.1 → orient2d p q r < 0 := by
          intro p hp q hq r hr hqr
          have hpq : p.1 < q.1 := hsep_x p hp q hq
          rw [orient2d_neg_iff_slope_gt hpq hqr]
          exact lt_trans (lt_of_le_of_lt (le_abs_self _) (hWR'_slope q hq r hr hqr))
            (hcross_slope p hp q hq)
        have hPgp : NoThreeCollinear P := by
          -- Any 3 distinct points in P have distinct x; sort by x and inspect block memberships.
          have hord : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p.1 < q.1 → q.1 < r.1 → orient2d p q r ≠ 0 := by
            intro p hp q hq r hr hpq hqr
            rcases Finset.mem_union.mp hp with hpL | hpR <;>
              rcases Finset.mem_union.mp hq with hqL | hqR <;>
              rcases Finset.mem_union.mp hr with hrL | hrR
            · exact hWL_gp p hpL q hqL r hrL (by intro h; rw [h] at hpq; exact lt_irrefl _ hpq)
                (by intro h; rw [h] at hpq; linarith) (by intro h; rw [h] at hqr; exact lt_irrefl _ hqr)
            · exact ne_of_gt (horient_LLR p hpL q hqL r hrR hpq)
            · exact absurd (hsep_x r hrL q hqR) (not_lt.mpr (le_of_lt hqr))
            · exact ne_of_lt (horient_LRR p hpL q hqR r hrR hqr)
            · exact absurd (hsep_x q hqL p hpR) (not_lt.mpr (le_of_lt hpq))
            · exact absurd (hsep_x q hqL p hpR) (not_lt.mpr (le_of_lt hpq))
            · exact absurd (hsep_x r hrL q hqR) (not_lt.mpr (le_of_lt hqr))
            · rcases Finset.mem_image.mp hpR with ⟨p0, hp0, rfl⟩
              rcases Finset.mem_image.mp hqR with ⟨q0, hq0, rfl⟩
              rcases Finset.mem_image.mp hrR with ⟨r0, hr0, rfl⟩
              have heq : orient2d (shift p0) (shift q0) (shift r0) = orient2d p0 q0 r0 := by
                unfold orient2d shift; ring
              rw [heq]
              exact hWR_gp p0 hp0 q0 hq0 r0 hr0
                (by intro h; subst h; dsimp [shift] at hpq; linarith)
                (by intro h; subst h; dsimp [shift] at hpq hqr; linarith)
                (by intro h; subst h; dsimp [shift] at hqr; linarith)
          intro p hp q hq r hr hpq hpr hqr
          rcases lt_or_gt_of_ne (hPxd p hp q hq hpq) with h1 | h1 <;>
            rcases lt_or_gt_of_ne (hPxd q hq r hr hqr) with h2 | h2 <;>
            rcases lt_or_gt_of_ne (hPxd p hp r hr hpr) with h3 | h3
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
        have hPcup : NoCup P a := by
          intro C hClen hCP hCcup
          -- Case 1: C[0] ∈ WR' -> every element of C is in WR' (by x-order!), contradicting hWR_cup.
          -- Case 2: C[0] ∈ WL -> at most 1 element of C is in WR' (else LRR gives orient < 0),
          -- so C.dropLast (length a - 1) lies entirely in WL, contradicting hWL_cup!
          have hC0 : C[0]'(by omega) ∈ P := hCP _ (List.getElem_mem _)
          rcases Finset.mem_union.mp hC0 with h0L | h0R
          · -- C.dropLast has length a - 1 and every element lies in WL
            have hall_init : ∀ i : ℕ, (hi : i + 1 < C.length) → C[i]'(by omega) ∈ WL := by
              intro i hi
              rcases Finset.mem_union.mp (hCP _ (List.getElem_mem (by omega : i < C.length))) with hL | hR
              · exact hL
              · exfalso
                have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => by subst h; exact Finset.disjoint_left.mp hdisj h0L hR)
                have hnext_R : C[i + 1]'hi ∈ WR' := by
                  rcases Finset.mem_union.mp (hCP _ (List.getElem_mem hi)) with h1L | h1R
                  · exact absurd (hsep_x _ h1L _ hR) (not_lt.mpr (le_of_lt (hCcup.1 i hi)))
                  · exact h1R
                have hneg := horient_LRR (C[0]'(by omega)) h0L (C[i]'(by omega)) hR (C[i + 1]'hi) hnext_R (hCcup.1 i hi)
                have hpos := isCup_orient_pos hCcup hi0 (by omega) hi
                linarith
            let C' := C.take (a - 1)
            apply hWL_cup C' (by simp [C', hClen])
            · intro x hx
              rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
              simp only [C', List.length_take, hClen] at hi
              have hi' : i + 1 < C.length := by omega
              simpa [C', List.getElem_take] using hall_init i hi'
            · constructor
              · intro i hi
                simp only [C', List.length_take, hClen] at hi
                simpa [C', List.getElem_take] using hCcup.1 i (by omega)
              · intro i hi
                simp only [C', List.length_take, hClen] at hi
                simpa [C', List.getElem_take] using hCcup.2 i (by omega)
          · -- All elements of C lie in WR'; unshift into WR!
            have hall_R : ∀ p ∈ C, p ∈ WR' := by
              intro p hp
              rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
              by_cases hi0 : i = 0
              · subst hi0; exact h0R
              · rcases Finset.mem_union.mp (hCP _ (List.getElem_mem hi)) with hL | hR
                · exact absurd (hsep_x _ hL _ h0R)
                    (not_lt.mpr (le_of_lt (list_x_strictMono hCcup.1 (Nat.pos_of_ne_zero hi0) hi)))
                · exact hR
            let unshift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - dx, p.2 - dy)
            apply hWR_cup (C.map unshift) (by simp [hClen])
            · intro x hx
              rcases List.mem_map.mp hx with ⟨p, hpC, rfl⟩
              rcases Finset.mem_image.mp (hall_R p hpC) with ⟨p0, hp0, rfl⟩
              simpa [unshift, shift] using hp0
            · constructor
              · intro i hi
                simp only [List.length_map] at hi
                have h := hCcup.1 i hi
                simp only [List.getElem_map, unshift]; linarith
              · intro i hi
                simp only [List.length_map] at hi
                have h := hCcup.2 i hi
                simp only [List.getElem_map, unshift, orient2d]
                unfold orient2d at h; linarith
        have hPcap : NoCap P b := by
          intro M hMlen hMP hMcap
          have hMlast : M[M.length - 1]'(by omega) ∈ P := hMP _ (List.getElem_mem _)
          rcases Finset.mem_union.mp hMlast with hlastL | hlastR
          · -- All elements of M lie in WL
            have hall_L : ∀ p ∈ M, p ∈ WL := by
              intro p hp
              rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
              by_cases hlast : i = M.length - 1
              · subst hlast; exact hlastL
              · rcases Finset.mem_union.mp (hMP _ (List.getElem_mem hi)) with hL | hR
                · exact hL
                · exact absurd (hsep_x _ hlastL _ hR)
                    (not_lt.mpr (le_of_lt (list_x_strictMono hMcap.1 (by omega) (by omega))))
            exact hWL_cap M hMlen hall_L hMcap
          · -- At most 1 element of M lies in WL (else LLR gives orient > 0), so M.tail lies in WR'!
            have hall_tail : ∀ i : ℕ, (hi : 1 ≤ i) → (hi' : i < M.length) → M[i]'hi' ∈ WR' := by
              intro i hi hi'
              rcases Finset.mem_union.mp (hMP _ (List.getElem_mem hi')) with hL | hR
              · exfalso
                have hprev_L : M[i - 1]'(by omega) ∈ WL := by
                  rcases Finset.mem_union.mp (hMP _ (List.getElem_mem (by omega : i - 1 < M.length))) with h1L | h1R
                  · exact h1L
                  · exact absurd (hsep_x _ hL _ h1R)
                      (not_lt.mpr (le_of_lt (list_x_strictMono hMcap.1 (by omega) hi')))
                have hi_lt : i < M.length - 1 := by
                  by_contra hge
                  have heq : i = M.length - 1 := by omega
                  subst heq; exact Finset.disjoint_left.mp hdisj hL hlastR
                have hpos := horient_LLR (M[i - 1]'(by omega)) hprev_L (M[i]'hi') hL
                  (M[M.length - 1]'(by omega)) hlastR (list_x_strictMono hMcap.1 (by omega) hi')
                have hneg := isCap_orient_neg hMcap (i := i - 1) (j := i) (k := M.length - 1)
                  (by omega) hi_lt (by omega)
                linarith
              · exact hR
            let unshift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - dx, p.2 - dy)
            apply hWR_cap ((M.drop 1).map unshift) (by simp [hMlen])
            · intro x hx
              rcases List.mem_map.mp hx with ⟨p, hpM, rfl⟩
              rcases List.mem_iff_getElem.mp hpM with ⟨j, hj, rfl⟩
              simp only [List.length_drop] at hj
              have hR : M[1 + j]'(by omega) ∈ WR' := hall_tail (1 + j) (by omega) (by omega)
              rw [List.getElem_drop]
              rcases Finset.mem_image.mp hR with ⟨p0, hp0, heq⟩
              rw [← heq]; simpa [unshift, shift] using hp0
            · constructor
              · intro i hi
                simp only [List.length_map, List.length_drop] at hi
                have h := hMcap.1 (1 + i) (by omega)
                simp only [List.getElem_map, List.getElem_drop, unshift]
                simpa [show 1 + (i + 1) = 1 + i + 1 by omega] using (by linarith : (M[1 + i]'(by omega)).1 - dx < (M[1 + i + 1]'(by omega)).1 - dx)
              · intro i hi
                simp only [List.length_map, List.length_drop] at hi
                have h := hMcap.2 (1 + i) (by omega)
                simp only [List.getElem_map, List.getElem_drop, unshift, orient2d]
                unfold orient2d at h
                have h1 : 1 + (i + 1) = 1 + i + 1 := by omega
                have h2 : 1 + (i + 2) = 1 + i + 2 := by omega
                simp only [h1, h2]
                linarith
        rw [← hn]
        exact ⟨P, hPcard, hPxd, hPgp, hPcup, hPcap⟩

/-- **Prong 3 (Pure Cup-Cap Walls at `35/36` and `126/127`):**
Explicit `x`-distinct general-position planar sets of sizes `33`, `34`, `35` avoid all
`6`-cups and `5`-caps (pure `(6-cup, 5-cap)` wall: max avoider `35`, forcing threshold `36`),
and a `126`-point planar set (`W(7, 6)`) avoids all `7`-cups and `6`-caps (pure
`(7-cup, 6-cap)` wall: max avoider `126`, forcing threshold `127`, i.e. `126/127`; under the
`1`-pole Tóth–Valtr central-projection convention, reserving one extreme pole shifts the
pole-inclusive counts by `+1` to `127` avoiders and forcing threshold `128`, i.e. `127/128`). -/
theorem prong3_cup_cap_walls :
    (∀ n ∈ ({33, 34, 35} : Finset ℕ), ∃ P : Finset (ℝ × ℝ),
      P.card = n ∧ XDistinct P ∧ NoThreeCollinear P ∧ NoCup P 6 ∧ NoCap P 5) ∧
    (∃ Q : Finset (ℝ × ℝ),
      Q.card = 126 ∧ XDistinct Q ∧ NoThreeCollinear Q ∧ NoCup Q 7 ∧ NoCap Q 6) := by
  constructor
  · rcases erdos_szekeres_cup_cap_sharp (a := 6) (b := 5) (by omega) (by omega) with
      ⟨W, hWcard, hWxd, hWgp, hWcup, hWcap⟩
    have h35 : W.card = 35 := by simpa [show Nat.choose 7 4 = 35 by decide] using hWcard
    intro n hn
    have hle : n ≤ W.card := by simp at hn; rcases hn with rfl | rfl | rfl <;> omega
    rcases Finset.exists_subset_card_eq hle with ⟨P, hPW, hPcard⟩
    exact ⟨P, hPcard,
      fun p hp q hq => hWxd p (hPW hp) q (hPW hq),
      fun p hp q hq r hr => hWgp p (hPW hp) q (hPW hq) r (hPW hr),
      fun L hL hLP => hWcup L hL (fun x hx => hPW (hLP x hx)),
      fun L hL hLP => hWcap L hL (fun x hx => hPW (hLP x hx))⟩
  · rcases erdos_szekeres_cup_cap_sharp (a := 7) (b := 6) (by omega) (by omega) with
      ⟨Q, hQcard, hQxd, hQgp, hQcup, hQcap⟩
    have h126 : Q.card = 126 := by simpa [show Nat.choose 9 5 = 126 by decide] using hQcard
    exact ⟨Q, h126, hQxd, hQgp, hQcup, hQcap⟩

/-! ### 4. Theorem 1.4: Valtr Cluster Elimination in `ℝ²` (under Frame and Gluing Hypotheses) -/

/-- Central projection `Φ̃(x, y) = (x / y, -1 / y)` on the upper half-plane `{y > 0}`.
Preserves all triple orientations and maps outward chains (bulging away from `(0, 0)`)
to strict `x`-monotone caps! -/
noncomputable def centralProj (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / p.2, -1 / p.2)

lemma centralProj_orient2d {p q r : ℝ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) (hr : 0 < r.2) :
    orient2d (centralProj p) (centralProj q) (centralProj r) =
      orient2d p q r / (p.2 * q.2 * r.2) := by
  unfold orient2d centralProj
  have hp0 : p.2 ≠ 0 := ne_of_gt hp
  have hq0 : q.2 ≠ 0 := ne_of_gt hq
  have hr0 : r.2 ≠ 0 := ne_of_gt hr
  field_simp [hp0, hq0, hr0]
  ring

lemma centralProj_x_lt_iff {p q : ℝ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    (centralProj p).1 < (centralProj q).1 ↔ orient2d p q (0, 0) < 0 := by
  unfold centralProj orient2d
  rw [div_lt_div_iff₀ hp hq]
  constructor <;> intro h <;> nlinarith

lemma centralProj_inj_on_pos {p q : ℝ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2)
    (heq : centralProj p = centralProj q) : p = q := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  unfold centralProj at h1 h2
  have hp0 : p.2 ≠ 0 := ne_of_gt hp
  have hq0 : q.2 ≠ 0 := ne_of_gt hq
  have hy : p.2 = q.2 := by
    have : -1 * q.2 = -1 * p.2 := by
      have := (div_eq_div_iff hp0 hq0).mp h2
      linarith
    linarith
  have hx : p.1 = q.1 := by
    rw [hy] at h1
    exact (div_left_inj' hq0).mp h1
  exact Prod.ext hx hy

/-- A single Valtr cluster `A` with reference point `o` lying in `K` (the convex hull of the
other clusters), after rotating/translating so `o = (0, 0)` and `A ⊂ {y > 0}`:
a `c`-point outward chain in `A` is a `c`-cap in `centralProj(A)`. -/
def IsOutwardChain (A : Finset (ℝ × ℝ)) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p ∈ A) ∧ IsCap (L.map centralProj)

/-- Local Valtr cluster hypothesis in adapted coordinates (`A ⊂ {y > 0}`, `K` strictly below
every line through two distinct points of `A`, i.e., `orient2d p q z < 0` whenever
`(centralProj p).1 < (centralProj q).1` and `z ∈ K`). -/
def ValtrClusterInFrame (A K : Finset (ℝ × ℝ)) : Prop :=
  A.Nonempty ∧
  (∀ p ∈ A, 0 < p.2) ∧
  NoThreeCollinear (A ∪ K) ∧
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → orient2d p q (0, 0) ≠ 0) ∧
  (∀ p ∈ A, ∀ q ∈ A, (centralProj p).1 < (centralProj q).1 →
    ∀ z ∈ K, orient2d p q z < 0)

/-- In a `ValtrClusterInFrame A K`, `centralProj '' A` is `x`-distinct and general position,
and every `k`-cup or `k`-cap in `centralProj '' A` pulls back to a convex `k`-gon in `A`. -/
lemma valtrCluster_size_bound {A K : Finset (ℝ × ℝ)} {c k : ℕ}
    (hc : 2 ≤ c) (hk : 3 ≤ k)
    (hV : ValtrClusterInFrame A K)
    (hnoK : NoConvexKGon A k)
    (hnoCap : ∀ L : List (ℝ × ℝ), L.length = c → ¬ IsOutwardChain A L) :
    A.card ≤ Nat.choose (k + c - 4) (k - 2) := by
  let A' : Finset (ℝ × ℝ) := A.image centralProj
  have hinj : Set.InjOn centralProj (A : Set (ℝ × ℝ)) := fun p hp q hq h =>
    centralProj_inj_on_pos (hV.2.1 p hp) (hV.2.1 q hq) h
  have hcard : A'.card = A.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  apply erdos_szekeres_cup_cap (a := k) (b := c) (by omega) hc
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h => hxy (congrArg centralProj h)
    intro heqx
    have h0 := hV.2.2.2.1 p hp q hq hpq
    have h1 : orient2d p q (0, 0) = 0 := by
      unfold centralProj at heqx
      have hp0 : p.2 ≠ 0 := ne_of_gt (hV.2.1 p hp)
      have hq0 : q.2 ≠ 0 := ne_of_gt (hV.2.1 q hq)
      have hmul : p.1 * q.2 = q.1 * p.2 := (div_eq_div_iff hp0 hq0).mp heqx
      unfold orient2d; linarith
    exact h0 h1
  · intro x hx y hy z hz hxy hxz hyz
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    rw [centralProj_orient2d (hV.2.1 p hp) (hV.2.1 q hq) (hV.2.1 r hr)]
    have hpos : 0 < p.2 * q.2 * r.2 := mul_pos (mul_pos (hV.2.1 p hp) (hV.2.1 q hq)) (hV.2.1 r hr)
    have hnz := hV.2.2.1 p (Finset.mem_union_left K hp) q (Finset.mem_union_left K hq)
      r (Finset.mem_union_left K hr)
      (fun h => hxy (congrArg centralProj h))
      (fun h => hxz (congrArg centralProj h))
      (fun h => hyz (congrArg centralProj h))
    exact div_ne_zero hnz (ne_of_gt hpos)
  · -- No k-cup in A': any k-cup in A' pulls back to a convex k-gon in A!
    intro L hLlen hLA' hLcup
    -- Pull back each element of L to its unique preimage in A:
    have hex_pre : ∀ x ∈ L, ∃ p ∈ A, centralProj p = x := fun x hx =>
      Finset.mem_image.mp (hLA' x hx)
    open Classical in
    let pre (x : ℝ × ℝ) : ℝ × ℝ :=
      if h : ∃ p ∈ A, centralProj p = x then h.choose else (0, 1)
    let L0 : List (ℝ × ℝ) := L.map pre
    have hL0_mem : ∀ p ∈ L0, p ∈ A := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨x, hxL, rfl⟩
      dsimp only [pre]
      simp only [hex_pre x hxL, ↓reduceDIte]
      exact (hex_pre x hxL).choose_spec.1
    have hL0_proj : ∀ i : ℕ, (hi : i < L.length) →
        centralProj (L0[i]'(by simpa [L0] using hi)) = L[i]'hi := by
      intro i hi
      simp only [L0, List.getElem_map, pre]
      have hx := hex_pre (L[i]'hi) (List.getElem_mem hi)
      simp only [hx, ↓reduceDIte]
      exact hx.choose_spec.2
    have hL0_nd : L0.Nodup := by
      have hndL := list_nodup_of_x_strictMono hLcup.1
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      apply Fin.ext
      have h1 := congrArg centralProj hij
      have hi : i.val < L.length := by simpa [L0] using i.isLt
      have hj : j.val < L.length := by simpa [L0] using j.isLt
      rw [hL0_proj i.val hi, hL0_proj j.val hj] at h1
      exact congrArg (Fin.val : Fin L.length → ℕ)
        ((List.nodup_iff_injective_getElem.mp hndL) (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) h1)
    have hSsub : L0.toFinset ⊆ A := fun p hp => hL0_mem p (List.mem_toFinset.mp hp)
    have hScard : L0.toFinset.card = k := by
      rw [List.toFinset_card_of_nodup hL0_nd, List.length_map, hLlen]
    apply hnoK L0.toFinset hSsub hScard
    -- Show L0.toFinset is in convex position using the exact same supporting lines as in A'!
    intro x hx hmem
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hx) with ⟨idx, hidx, rfl⟩
    have hidxL : idx < L.length := by simpa [L0] using hidx
    -- For every 0 ≤ i < j < l < L0.length, orient2d L0[i] L0[j] L0[l] > 0!
    have horient0 : ∀ i j l : ℕ, (hij : i < j) → (hjl : j < l) → (hl : l < L0.length) →
        0 < orient2d (L0[i]'(by omega)) (L0[j]'(by omega)) (L0[l]'hl) := by
      intro i j l hij hjl hl
      have hl' : l < L.length := by simpa [L0] using hl
      have hpos := isCup_orient_pos hLcup hij hjl hl'
      rw [← hL0_proj i (by omega), ← hL0_proj j (by omega), ← hL0_proj l hl',
          centralProj_orient2d
            (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))
            (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))
            (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))] at hpos
      have hden : 0 < (L0[i]'(by omega)).2 * (L0[j]'(by omega)).2 * (L0[l]'hl).2 :=
        mul_pos (mul_pos (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))
                         (hV.2.1 _ (hL0_mem _ (List.getElem_mem _))))
                (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))
      exact (div_pos_iff_of_pos_right hden).mp hpos
    -- Pick supporting line separating L0[idx] from L0.toFinset.erase L0[idx]:
    -- If idx = 0: line from L0[0] to L0[1] (actually ray from (0,0) through L0[0] separates strictly!).
    -- Even better: for idx = 0, orient2d (0,0) L0[0] L0[j] < 0? Wait: orient2d L0[0] L0[j] (0,0) < 0
    -- means orient2d (0,0) L0[0] L0[j] = orient2d L0[0] L0[j] (0,0) < 0 for ALL j > 0!
    -- For idx = last: orient2d (0,0) L0[last] L0[j] = -orient2d L0[j] L0[last] (0,0) > 0 for ALL j < last!
    -- For 0 < idx < last: line from L0[idx-1] to L0[idx+1] has orient2d < 0 at L0[idx] and >= 0 on rest!
    by_cases h0 : idx = 0
    · subst h0
      have hall_neg : ∀ y ∈ L0.toFinset.erase L0[0], orient2d (0, 0) L0[0] y < 0 := by
        intro y hy
        rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_of_mem_erase hy)) with ⟨j, hj, rfl⟩
        have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => by subst h; exact Finset.ne_of_mem_erase hy rfl)
        have hlt : (centralProj L0[0]).1 < (centralProj (L0[j]'hj)).1 := by
          rw [hL0_proj 0 hidxL, hL0_proj j (by simpa [L0] using hj)]
          exact list_x_strictMono hLcup.1 hj0 (by simpa [L0] using hj)
        have h := (centralProj_x_lt_iff (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))
          (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))).mp hlt
        have heq : orient2d (0, 0) L0[0] (L0[j]'hj) = orient2d L0[0] (L0[j]'hj) (0, 0) := by
          unfold orient2d; ring
        rw [heq]; exact h
      have hneg := orient2d_neg_of_mem_convexHull hmem hall_neg
      rw [orient2d_self_right] at hneg; linarith
    · by_cases hlast : idx + 1 = L0.length
      · have hall_pos : ∀ y ∈ L0.toFinset.erase L0[idx], 0 < orient2d (0, 0) L0[idx] y := by
          intro y hy
          rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_of_mem_erase hy)) with ⟨j, hj, rfl⟩
          have hji : j < idx := lt_of_le_of_ne (by omega) (fun h => by subst h; exact Finset.ne_of_mem_erase hy rfl)
          have hlt : (centralProj (L0[j]'hj)).1 < (centralProj L0[idx]).1 := by
            rw [hL0_proj j (by simpa [L0] using hj), hL0_proj idx hidxL]
            exact list_x_strictMono hLcup.1 hji hidxL
          have h := (centralProj_x_lt_iff (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))
            (hV.2.1 _ (hL0_mem _ (List.getElem_mem _)))).mp hlt
          have heq : orient2d (0, 0) L0[idx] (L0[j]'hj) = -orient2d (L0[j]'hj) L0[idx] (0, 0) := by
            unfold orient2d; ring
          rw [heq]; linarith
        have hpos := orient2d_pos_of_mem_convexHull hmem hall_pos
        rw [orient2d_self_right] at hpos; linarith
      · let p := L0[idx - 1]'(by omega)
        let q := L0[idx + 1]'(by omega)
        have hneg_x : orient2d p q L0[idx] < 0 := by
          rw [orient2d_swap23]
          linarith [horient0 (idx - 1) idx (idx + 1) (by omega) (by omega) (by omega)]
        have hnn_rest : ∀ y ∈ L0.toFinset.erase L0[idx], 0 ≤ orient2d p q y := by
          intro y hy
          rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_of_mem_erase hy)) with ⟨j, hj, rfl⟩
          have hji : j ≠ idx := fun h => by subst h; exact Finset.ne_of_mem_erase hy rfl
          by_cases h1 : j = idx - 1
          · subst h1; simp [p, orient2d_self_left]
          · by_cases h2 : j = idx + 1
            · subst h2; simp [q, orient2d_self_right]
            · rcases lt_or_gt_of_ne h1 with hlt | hgt
              · have hpos := horient0 j (idx - 1) (idx + 1) hlt (by omega) (by omega)
                have heq : orient2d p q (L0[j]'hj) = orient2d (L0[j]'hj) p q := by unfold orient2d; ring
                rw [heq]; exact le_of_lt hpos
              · exact le_of_lt (horient0 (idx - 1) (idx + 1) j (by omega) (by omega) hj)
        have hnn_x := orient2d_nonneg_of_mem_convexHull hmem hnn_rest
        linarith
  · -- No c-cap in A': pulls back directly to a c-element outward chain in A!
    intro M hMlen hMA' hMcap
    have hex_pre : ∀ x ∈ M, ∃ p ∈ A, centralProj p = x := fun x hx =>
      Finset.mem_image.mp (hMA' x hx)
    open Classical in
    let pre (x : ℝ × ℝ) : ℝ × ℝ :=
      if h : ∃ p ∈ A, centralProj p = x then h.choose else (0, 1)
    let M0 : List (ℝ × ℝ) := M.map pre
    have hM0_map : M0.map centralProj = M := by
      apply List.ext_getElem (by simp [M0])
      intro i hi1 hi2
      simp only [M0, List.getElem_map, pre]
      have hx := hex_pre (M[i]'hi2) (List.getElem_mem hi2)
      simp only [hx, ↓reduceDIte]
      exact hx.choose_spec.2
    apply hnoCap M0 (by simp [M0, hMlen])
    refine ⟨?_, by rw [hM0_map]; exact hMcap⟩
    intro p hp
    rcases List.mem_map.mp hp with ⟨x, hxM, rfl⟩
    dsimp only [pre]
    simp only [hex_pre x hxM, ↓reduceDIte]
    exact (hex_pre x hxM).choose_spec.1

/-- **Theorem 1.4 (Valtr Cluster Elimination under Frame and Gluing Hypotheses at `k = 7`, `n = 33`):**
Suppose `m` pairwise disjoint nonempty clusters `A : Fin m → Finset (ℝ × ℝ)` satisfy the
explicit hypotheses:
1. Their union `P = Finset.univ.biUnion A` has no convex `7`-gon (`hno7`);
2. Each cluster `A t` of size `≥ 2` lies in a common adapted central-projection frame
   against `K_t = ⋃_{s ≠ t} A s` (`hframe : ValtrClusterInFrame`), so having no outward
   `(c t + 1)`-chain bounds `(A t).card ≤ Nat.choose (7 + (c t + 1) - 4) (7 - 2)`;
3. The outward-chain gluing inequality `∑ t, (C t).length ≤ 6` holds for every family of
   nonempty outward chains `C t` in `A t` (`hglue`, assumed directly rather than derived
   from planar mutual avoidance).
Then:
- **(a)** For `m ≥ 4` with all `(A t).card ≥ 2`, NO such configuration exists;
- **(b)** For `m = 3` with all `(A t).card ≥ 2`, `P.card ≤ 18 < 33`;
- **(c)** For `m = 3` with one singleton and two clusters of size `≥ 2`, `P.card ≤ 28 < 33`
  from the self-contained monotone cup-cap bound (under `hframe` and `hglue`, without
  importing Baek's 2025 refinement to `23`). -/
theorem thm1_4_strong_valtr_clusters {m : ℕ} (A : Fin m → Finset (ℝ × ℝ))
    (hdisj : Pairwise (fun s t => Disjoint (A s) (A t)))
    (hne : ∀ t : Fin m, (A t).Nonempty)
    (hno7 : NoConvexKGon (Finset.univ.biUnion A) 7)
    (hframe : ∀ t : Fin m, 2 ≤ (A t).card →
      ValtrClusterInFrame (A t) ((Finset.univ.erase t).biUnion A))
    (hglue : ∀ (C : Fin m → List (ℝ × ℝ)),
      (∀ t : Fin m, (C t).length ≥ 1 ∧ IsOutwardChain (A t) (C t)) →
      (∑ t : Fin m, (C t).length) ≤ 6) :
    -- (a) m >= 4 with all clusters >= 2 is impossible:
    (4 ≤ m → (∀ t : Fin m, 2 ≤ (A t).card) → False) ∧
    -- (b) m = 3 with all clusters >= 2 forces total size <= 18:
    (m = 3 → (∀ t : Fin m, 2 ≤ (A t).card) → (Finset.univ.biUnion A).card ≤ 18) ∧
    -- (c) m = 3 with one singleton and two clusters >= 2 forces total size <= 28:
    (m = 3 → (∃ t0 : Fin m, (A t0).card = 1 ∧ ∀ t : Fin m, t ≠ t0 → 2 ≤ (A t).card) →
      (Finset.univ.biUnion A).card ≤ 28) := by
  -- Helper: every cluster with |A t| >= 1 has a 1-element outward chain; every cluster with
  -- |A t| >= 2 has a 2-element outward chain (any 2 distinct points ordered by centralProj.1!).
  have hchain1 : ∀ t : Fin m, ∃ L : List (ℝ × ℝ), L.length = 1 ∧ IsOutwardChain (A t) L := by
    intro t
    rcases hne t with ⟨p, hp⟩
    refine ⟨[p], rfl, fun x hx => by simp at hx; subst hx; exact hp, ?_⟩
    exact ⟨fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  have hchain2 : ∀ t : Fin m, 2 ≤ (A t).card →
      ∃ L : List (ℝ × ℝ), L.length = 2 ∧ IsOutwardChain (A t) L := by
    intro t ht2
    have hV := hframe t ht2
    rcases Finset.one_lt_card.mp (by omega : 1 < (A t).card) with ⟨p, hp, q, hq, hpq⟩
    have hne_x : (centralProj p).1 ≠ (centralProj q).1 := by
      intro heq
      have hp0 : p.2 ≠ 0 := ne_of_gt (hV.2.1 p hp)
      have hq0 : q.2 ≠ 0 := ne_of_gt (hV.2.1 q hq)
      have hmul : p.1 * q.2 = q.1 * p.2 := (div_eq_div_iff hp0 hq0).mp heq
      exact hV.2.2.2.1 p hp q hq hpq (by unfold orient2d; linarith)
    rcases lt_or_gt_of_ne hne_x with hlt | hgt
    · refine ⟨[p, q], rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, ?_⟩
      refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hlt
    · refine ⟨[q, p], rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption, ?_⟩
      refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hgt
  have hcard_union : (Finset.univ.biUnion A).card = ∑ t : Fin m, (A t).card :=
    Finset.card_biUnion (fun s _ t _ hst => hdisj hst)
  have hno7_sub : ∀ t : Fin m, NoConvexKGon (A t) 7 := fun t S hS =>
    hno7 S (hS.trans (Finset.subset_biUnion_of_mem A (Finset.mem_univ t)))
  refine ⟨?_, ?_, ?_⟩
  · -- (a) m >= 4, all >= 2: pick length-2 chain in each cluster -> sum = 2*m >= 8 > 6!
    intro hm4 hall2
    choose C hClen hCchain using fun t => hchain2 t (hall2 t)
    have hle6 := hglue C (fun t => ⟨by have := hClen t; omega, hCchain t⟩)
    have hsum : ∑ t : Fin m, (C t).length = 2 * m := by
      simp [hClen, Finset.sum_const, mul_comm]
    omega
  · -- (b) m = 3, all >= 2: no cluster can have a 3-element outward chain (else 3+2+2=7>6),
    -- so each cluster has card <= C(7+3-4, 5) = 6 -> sum <= 18!
    intro hm3 hall2
    have hle6_each : ∀ t : Fin m, (A t).card ≤ 6 := by
      intro t
      have hno3 : ∀ L : List (ℝ × ℝ), L.length = 3 → ¬ IsOutwardChain (A t) L := by
        intro L hLlen hLchain
        choose C2 hC2len hC2chain using fun s => hchain2 s (hall2 s)
        let C : Fin m → List (ℝ × ℝ) := fun s => if s = t then L else C2 s
        have hsum_le := hglue C (fun s => by
          dsimp only [C]; split_ifs with hst
          · subst hst; exact ⟨by omega, hLchain⟩
          · exact ⟨by have := hC2len s; omega, hC2chain s⟩)
        have hsum_eq : ∑ s : Fin m, (C s).length = 3 + 2 * (m - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
          have h1 : (C t).length = 3 := by simp [C, hLlen]
          have h2 : ∑ s ∈ Finset.univ.erase t, (C s).length = ∑ _s ∈ Finset.univ.erase t, 2 := by
            apply Finset.sum_congr rfl
            intro s hs
            simp [C, Finset.ne_of_mem_erase hs, hC2len s]
          rw [h1, h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        omega
      have hb := valtrCluster_size_bound (c := 3) (k := 7) (by omega) (by omega)
        (hframe t (hall2 t)) (hno7_sub t) hno3
      simpa [show Nat.choose 6 5 = 6 by decide] using hb
    rw [hcard_union]
    have hle : ∑ t : Fin m, (A t).card ≤ ∑ _t : Fin m, 6 :=
      Finset.sum_le_sum (fun t _ => hle6_each t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  · -- (c) m = 3, one singleton t0, two clusters t1, t2 >= 2:
    -- Neither t1 nor t2 can have a 4-chain (else 1+4+2=7>6), and they cannot BOTH have a 3-chain
    -- (else 1+3+3=7>6). So one has no 3-chain (<= 6) and the other has no 4-chain (<= C(7,5)=21),
    -- giving total <= 1 + 6 + 21 = 28!
    intro hm3 ⟨t0, ht0_1, hother2⟩
    have hno4 : ∀ t : Fin m, t ≠ t0 → ∀ L : List (ℝ × ℝ), L.length = 4 → ¬ IsOutwardChain (A t) L := by
      intro t htt0 L hLlen hLchain
      rcases hchain1 t0 with ⟨C0, hC0len, hC0chain⟩
      -- Pick the third cluster t' != t0, t' != t
      let C : Fin m → List (ℝ × ℝ) := fun s =>
        if h1 : s = t then L
        else if h2 : s = t0 then C0
        else (hchain2 s (hother2 s h2)).choose
      have hsum_le := hglue C (fun s => by
        dsimp only [C]; split_ifs with h1 h2
        · subst h1; exact ⟨by omega, hLchain⟩
        · subst h2; exact ⟨by omega, hC0chain⟩
        · exact ⟨by have := (hchain2 s (hother2 s h2)).choose_spec.1; omega,
                 (hchain2 s (hother2 s h2)).choose_spec.2⟩)
      have hsum_eq : ∑ s : Fin m, (C s).length = 7 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have ht0_in : t0 ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨htt0.symm, Finset.mem_univ t0⟩
        rw [← Finset.add_sum_erase _ _ ht0_in]
        have h1 : (C t).length = 4 := by simp [C, hLlen]
        have h2 : (C t0).length = 1 := by simp [C, htt0.symm, hC0len]
        have hrem_card : ((Finset.univ.erase t).erase t0).card = 1 := by
          rw [Finset.card_erase_of_mem ht0_in, Finset.card_erase_of_mem (Finset.mem_univ t),
              Finset.card_univ, Fintype.card_fin]; omega
        have h3 : ∑ s ∈ (Finset.univ.erase t).erase t0, (C s).length =
            ∑ _s ∈ (Finset.univ.erase t).erase t0, 2 := by
          apply Finset.sum_congr rfl
          intro s hs
          have hst0 : s ≠ t0 := Finset.ne_of_mem_erase hs
          have hst : s ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
          simp only [C, hst, hst0, ↓reduceDIte]
          exact (hchain2 s (hother2 s hst0)).choose_spec.1
        rw [h1, h2, h3, Finset.sum_const, hrem_card]; simp
      omega
    have hle21 : ∀ t : Fin m, t ≠ t0 → (A t).card ≤ 21 := by
      intro t htt0
      have hb := valtrCluster_size_bound (c := 4) (k := 7) (by omega) (by omega)
        (hframe t (hother2 t htt0)) (hno7_sub t) (hno4 t htt0)
      simpa [show Nat.choose 7 5 = 21 by decide] using hb
    -- Pick the two non-singleton clusters t1, t2:
    have hcard_er : (Finset.univ.erase t0).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_eq_two.mp hcard_er with ⟨t1, t2, ht12, her_eq⟩
    have ht1_ne : t1 ≠ t0 := Finset.ne_of_mem_erase (show t1 ∈ Finset.univ.erase t0 by rw [her_eq]; simp)
    have ht2_ne : t2 ≠ t0 := Finset.ne_of_mem_erase (show t2 ∈ Finset.univ.erase t0 by rw [her_eq]; simp)
    have hsum_split : (Finset.univ.biUnion A).card = (A t0).card + (A t1).card + (A t2).card := by
      rw [hcard_union, ← Finset.add_sum_erase _ _ (Finset.mem_univ t0), her_eq,
          Finset.sum_pair ht12]
      omega
    -- Cannot have BOTH a 3-chain in A t1 AND a 3-chain in A t2 (else 1 + 3 + 3 = 7 > 6)!
    have hnot_both3 : ¬ ((∃ L1 : List (ℝ × ℝ), L1.length = 3 ∧ IsOutwardChain (A t1) L1) ∧
                         (∃ L2 : List (ℝ × ℝ), L2.length = 3 ∧ IsOutwardChain (A t2) L2)) := by
      rintro ⟨⟨L1, hL1len, hL1c⟩, ⟨L2, hL2len, hL2c⟩⟩
      rcases hchain1 t0 with ⟨C0, hC0len, hC0c⟩
      let C : Fin m → List (ℝ × ℝ) := fun s =>
        if s = t0 then C0 else if s = t1 then L1 else L2
      have hsum_le := hglue C (fun s => by
        dsimp only [C]; split_ifs with h1 h2
        · subst h1; exact ⟨by omega, hC0c⟩
        · subst h2; exact ⟨by omega, hL1c⟩
        · have hs_mem : s ∈ Finset.univ.erase t0 := Finset.mem_erase.mpr ⟨h1, Finset.mem_univ s⟩
          rw [her_eq] at hs_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
          have hs2 : s = t2 := hs_mem.resolve_left h2
          subst hs2; exact ⟨by omega, hL2c⟩)
      have hsum_eq : ∑ s : Fin m, (C s).length = 7 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0), her_eq, Finset.sum_pair ht12]
        simp [C, ht1_ne, ht2_ne, ht12.symm, hC0len, hL1len, hL2len]
      omega
    rw [hsum_split, ht0_1]
    by_cases h1 : ∃ L1 : List (ℝ × ℝ), L1.length = 3 ∧ IsOutwardChain (A t1) L1
    · have hno3_t2 : ∀ L2 : List (ℝ × ℝ), L2.length = 3 → ¬ IsOutwardChain (A t2) L2 :=
        fun L2 hlen hc => hnot_both3 ⟨h1, ⟨L2, hlen, hc⟩⟩
      have hb2 := valtrCluster_size_bound (c := 3) (k := 7) (by omega) (by omega)
        (hframe t2 (hother2 t2 ht2_ne)) (hno7_sub t2) hno3_t2
      have h6 : (A t2).card ≤ 6 := by simpa [show Nat.choose 6 5 = 6 by decide] using hb2
      have h21 := hle21 t1 ht1_ne
      omega
    · have hno3_t1 : ∀ L1 : List (ℝ × ℝ), L1.length = 3 → ¬ IsOutwardChain (A t1) L1 :=
        fun L1 hlen hc => h1 ⟨L1, hlen, hc⟩
      have hb1 := valtrCluster_size_bound (c := 3) (k := 7) (by omega) (by omega)
        (hframe t1 (hother2 t1 ht1_ne)) (hno7_sub t1) hno3_t1
      have h6 : (A t1).card ≤ 6 := by simpa [show Nat.choose 6 5 = 6 by decide] using hb1
      have h21 := hle21 t2 ht2_ne
      omega

end ErdosSzekeres33
