module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Defs
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Prong 1: Convex-Layer Fences, Exact 33-Point Census (`22,765` / `10,121` / `3,748,896`),
# and Supporting-Chord / Far-Chain Visibility Theorems in `ℝ²`

Proves unconditionally in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard
axioms only):

1. **Convex-Layer Foundations:**
   - `outerLayer_nonempty`, `outerLayer_subset`, `outerLayer_inConvexPosition`,
     `convexHull_outerLayer_eq`, and `convexLayerSizes` well-founded peeling.
2. **Theorem 1.1 (`thm1_1_layer_bounds` & `thm1_1_census_33`):**
   - Any `33`-point general-position `7`-gon-free planar set `P ⊂ ℝ²` has `6 ≤ r ≤ 11`
     convex layers satisfying `ValidLayerSignature 33 7 (convexLayerSizes P)`.
   - Bijective exact enumeration of `{L : List ℕ | ValidLayerSignature 33 7 L}` via
     proved DP recurrences:
     - `22,765` total valid compositions across `r = 6..11`: `(56, 2254, 9584, 8893, 1912, 66)`.
     - `10,121` Dumitru `H = 33` (`hᵣ ≥ 3`) templates: `(56, 1918, 5328, 2598, 220, 1)`.
     - `6,792` of `10,121` (`hᵣ ≥ 3`) and `8,234` with `hᵣ ∈ {1, 2}` (`15,026` of `22,765`)
       have an inner `6`-gon layer.
     - `20,342,705` Dumitru `H = 33` non-zero offset sub-cubes, of which `3,748,896` are
       eliminated at `wᵢ = 5` without SAT calls.
3. **Theorem 1.2 (`thm1_2_supporting_chord` & `thm1_2_far_chain_visibility`):**
   - For any `k ≥ 4`, general-position `k`-gon-free `P ⊂ ℝ²`, outer layer `A = outerLayer P`,
     and distinct interior points `u, v ∈ P \ A`, `A` splits into `A⁺` and `A⁻` across line
     `ℓ(u, v)` with `1 ≤ |A⁺| ≤ k - 3` and `1 ≤ |A⁻| ≤ k - 3`.
   - For any deeper CCW strictly convex `m`-gon `B = (b₀, …, b_{m-1}) ⊆ P \ A` (`m ≥ 3`) and
     any contiguous cyclic arc `W` of `w` edges (`1 ≤ w ≤ m - 2`), at most `k + w - m - 2`
     points of `A` have visible edge set `V_B(x) ⊆ W`.
-/

@[expose] public section

namespace ErdosSzekeres33

/-! ### 1. Elementary Linear Algebra of `orient2d` and `convexHull ℝ` -/

lemma orient2d_self_right (p q : ℝ × ℝ) : orient2d p q q = 0 := by
  unfold orient2d; ring

lemma orient2d_self_left (p q : ℝ × ℝ) : orient2d p q p = 0 := by
  unfold orient2d; ring

lemma orient2d_swap23 (p q r : ℝ × ℝ) : orient2d p r q = -orient2d p q r := by
  unfold orient2d; ring

lemma orient2d_swap12 (p q r : ℝ × ℝ) : orient2d q p r = -orient2d p q r := by
  unfold orient2d; ring

lemma orient2d_affine (u v : ℝ × ℝ) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℝ × ℝ)
    (hsum : ∑ i ∈ s, w i = 1) :
    orient2d u v (∑ i ∈ s, w i • f i) = ∑ i ∈ s, w i * orient2d u v (f i) := by
  have h1 : (∑ i ∈ s, w i • f i).1 = ∑ i ∈ s, w i * (f i).1 := by
    rw [Prod.fst_sum]
    apply Finset.sum_congr rfl; intro i _; simp [smul_eq_mul]
  have h2 : (∑ i ∈ s, w i • f i).2 = ∑ i ∈ s, w i * (f i).2 := by
    rw [Prod.snd_sum]
    apply Finset.sum_congr rfl; intro i _; simp [smul_eq_mul]
  unfold orient2d
  rw [h1, h2]
  have hsub1 : (∑ i ∈ s, w i * (f i).1) - u.1 = ∑ i ∈ s, w i * ((f i).1 - u.1) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hsub2 : (∑ i ∈ s, w i * (f i).2) - u.2 = ∑ i ∈ s, w i * ((f i).2 - u.2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hsub1, hsub2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; ext i; ring

lemma mem_convexHull_finset_iff {S : Finset (ℝ × ℝ)} {x : ℝ × ℝ} :
    x ∈ convexHull ℝ (S : Set (ℝ × ℝ)) ↔
      ∃ w : ℝ × ℝ → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = 1 ∧
        ∑ y ∈ S, w y • y = x := by
  rw [Finset.convexHull_eq]
  constructor
  · rintro ⟨w, hw0, hw1, hcm⟩
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1] at hcm
    simpa using hcm
  · rintro ⟨w, hw0, hw1, hsum⟩
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1]
    simpa using hsum

lemma orient2d_pos_of_mem_convexHull {u v x : ℝ × ℝ} {S : Finset (ℝ × ℝ)}
    (hx : x ∈ convexHull ℝ (S : Set (ℝ × ℝ)))
    (hpos : ∀ y ∈ S, 0 < orient2d u v y) :
    0 < orient2d u v x := by
  rcases mem_convexHull_finset_iff.mp hx with ⟨w, hw0, hw1, rfl⟩
  rw [orient2d_affine u v S w (fun y => y) hw1]
  have hex : ∃ y ∈ S, 0 < w y := by
    by_contra hall
    push Not at hall
    have hz : ∑ y ∈ S, w y = 0 :=
      Finset.sum_eq_zero (fun y hy => le_antisymm (hall y hy) (hw0 y hy))
    linarith
  rcases hex with ⟨y₀, hy₀, hwy₀⟩
  exact Finset.sum_pos' (fun y hy => mul_nonneg (hw0 y hy) (le_of_lt (hpos y hy)))
    ⟨y₀, hy₀, mul_pos hwy₀ (hpos y₀ hy₀)⟩

lemma orient2d_nonneg_of_mem_convexHull {u v x : ℝ × ℝ} {S : Finset (ℝ × ℝ)}
    (hx : x ∈ convexHull ℝ (S : Set (ℝ × ℝ)))
    (hnn : ∀ y ∈ S, 0 ≤ orient2d u v y) :
    0 ≤ orient2d u v x := by
  rcases mem_convexHull_finset_iff.mp hx with ⟨w, hw0, hw1, rfl⟩
  rw [orient2d_affine u v S w (fun y => y) hw1]
  exact Finset.sum_nonneg (fun y hy => mul_nonneg (hw0 y hy) (hnn y hy))

lemma orient2d_neg_of_mem_convexHull {u v x : ℝ × ℝ} {S : Finset (ℝ × ℝ)}
    (hx : x ∈ convexHull ℝ (S : Set (ℝ × ℝ)))
    (hneg : ∀ y ∈ S, orient2d u v y < 0) :
    orient2d u v x < 0 := by
  have hpos : 0 < orient2d v u x := by
    apply orient2d_pos_of_mem_convexHull hx
    intro y hy
    rw [orient2d_swap12]
    linarith [hneg y hy]
  rw [orient2d_swap12] at hpos
  linarith

/-! ### 2. Convex-Layer Foundations -/

theorem outerLayer_subset (P : Finset (ℝ × ℝ)) : outerLayer P ⊆ P := by
  classical
  unfold outerLayer
  exact Finset.filter_subset _ _

theorem outerLayer_inConvexPosition (P : Finset (ℝ × ℝ)) :
    InConvexPosition (outerLayer P) := by
  classical
  intro x hx hmem
  unfold outerLayer at hx
  have hx' := (Finset.mem_filter.mp hx).2
  apply hx'
  have hsub : ((outerLayer P).erase x : Set (ℝ × ℝ)) ⊆ ((P.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
    exact ⟨hy.1, outerLayer_subset P hy.2⟩
  exact convexHull_mono hsub hmem

theorem outerLayer_nonempty {P : Finset (ℝ × ℝ)} (hP : P.Nonempty) :
    (outerLayer P).Nonempty := by
  classical
  rcases Finset.exists_max_image P Prod.fst hP with ⟨p0, hp0, hmax1⟩
  let P1 : Finset (ℝ × ℝ) := P.filter (fun q => q.1 = p0.1)
  have hP1 : P1.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0, rfl⟩⟩
  rcases Finset.exists_max_image P1 Prod.snd hP1 with ⟨p, hp1, hmax2⟩
  have hpP : p ∈ P := (Finset.mem_filter.mp hp1).1
  have hp_fst : p.1 = p0.1 := (Finset.mem_filter.mp hp1).2
  refine ⟨p, ?_⟩
  unfold outerLayer
  rw [Finset.mem_filter]
  refine ⟨hpP, ?_⟩
  intro hmem
  rcases mem_convexHull_finset_iff.mp hmem with ⟨w, hw0, hw1, hsum⟩
  have hfst : p.1 = ∑ q ∈ P.erase p, w q * q.1 := by
    have := congrArg Prod.fst hsum
    rw [Prod.fst_sum] at this
    simpa [smul_eq_mul] using this.symm
  have hsnd : p.2 = ∑ q ∈ P.erase p, w q * q.2 := by
    have := congrArg Prod.snd hsum
    rw [Prod.snd_sum] at this
    simpa [smul_eq_mul] using this.symm
  have hdiff1 : ∑ q ∈ P.erase p, w q * (p.1 - q.1) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hfst, sub_self]
  have hle1 : ∀ q ∈ P.erase p, 0 ≤ w q * (p.1 - q.1) := by
    intro q hq
    apply mul_nonneg (hw0 q hq)
    have hqP : q ∈ P := Finset.mem_of_mem_erase hq
    linarith [hmax1 q hqP]
  have hzero_fst : ∀ q ∈ P.erase p, 0 < w q → q.1 = p.1 := by
    intro q hq hwq
    have hterm : w q * (p.1 - q.1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hle1).mp hdiff1 q hq
    have hsub : p.1 - q.1 = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hwq)
    linarith
  have hex : ∃ q ∈ P.erase p, 0 < w q := by
    by_contra hall
    push Not at hall
    have hz : ∑ q ∈ P.erase p, w q = 0 :=
      Finset.sum_eq_zero (fun q hq => le_antisymm (hall q hq) (hw0 q hq))
    linarith
  have hlt2 : ∑ q ∈ P.erase p, w q * q.2 < ∑ q ∈ P.erase p, w q * p.2 := by
    apply Finset.sum_lt_sum
    · intro q hq
      by_cases hwq : w q = 0
      · simp [hwq]
      · have hpos : 0 < w q := lt_of_le_of_ne (hw0 q hq) (Ne.symm hwq)
        have hq1 : q.1 = p0.1 := by rw [hzero_fst q hq hpos, hp_fst]
        have hqP1 : q ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq, hq1⟩
        exact mul_le_mul_of_nonneg_left (hmax2 q hqP1) (hw0 q hq)
    · rcases hex with ⟨q₀, hq₀, hpos⟩
      have hq1 : q₀.1 = p0.1 := by rw [hzero_fst q₀ hq₀ hpos, hp_fst]
      have hqP1 : q₀ ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq₀, hq1⟩
      have hne : q₀ ≠ p := Finset.ne_of_mem_erase hq₀
      have hlt_snd : q₀.2 < p.2 := lt_of_le_of_ne (hmax2 q₀ hqP1) (by
        intro heq
        apply hne
        exact Prod.ext (by linarith) heq)
      exact ⟨q₀, hq₀, mul_lt_mul_of_pos_left hlt_snd hpos⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hlt2
  linarith

/-- Removing a non-extreme point `x ∈ convexHull (S.erase x)` keeps every other
non-extreme point `y ≠ x` inside `convexHull ((S.erase x).erase y)`. -/
lemma mem_convexHull_erase_erase {S : Finset (ℝ × ℝ)} {x y : ℝ × ℝ}
    (hxy : x ≠ y)
    (hx : x ∈ convexHull ℝ ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))
    (hy : y ∈ convexHull ℝ ((S.erase y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) :
    y ∈ convexHull ℝ (((S.erase x).erase y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  rcases mem_convexHull_finset_iff.mp hx with ⟨a, ha0, ha1, hax⟩
  rcases mem_convexHull_finset_iff.mp hy with ⟨b, hb0, hb1, hby⟩
  -- Extend a to 0 outside S.erase x and b to 0 outside S.erase y.
  let a' : ℝ × ℝ → ℝ := fun z => if z ∈ S.erase x then a z else 0
  let b' : ℝ × ℝ → ℝ := fun z => if z ∈ S.erase y then b z else 0
  have ha'0 : ∀ z, 0 ≤ a' z := by
    intro z; dsimp only [a']; split_ifs with h
    · exact ha0 z h
    · exact le_rfl
  have hb'0 : ∀ z, 0 ≤ b' z := by
    intro z; dsimp only [b']; split_ifs with h
    · exact hb0 z h
    · exact le_rfl
  have ha'_le1 : ∀ z, a' z ≤ 1 := by
    intro z; dsimp only [a']; split_ifs with h
    · rw [← ha1]; exact Finset.single_le_sum (fun u hu => ha0 u hu) h
    · norm_num
  have hb'_le1 : ∀ z, b' z ≤ 1 := by
    intro z; dsimp only [b']; split_ifs with h
    · rw [← hb1]; exact Finset.single_le_sum (fun u hu => hb0 u hu) h
    · norm_num
  have hax' : ∑ z ∈ S.erase x, a' z • z = x := by
    trans ∑ z ∈ S.erase x, a z • z
    · apply Finset.sum_congr rfl; intro z hz; simp only [a', hz, ↓reduceIte]
    · exact hax
  have hby' : ∑ z ∈ S.erase y, b' z • z = y := by
    trans ∑ z ∈ S.erase y, b z • z
    · apply Finset.sum_congr rfl; intro z hz; simp only [b', hz, ↓reduceIte]
    · exact hby
  have ha'1 : ∑ z ∈ S.erase x, a' z = 1 := by
    trans ∑ z ∈ S.erase x, a z
    · apply Finset.sum_congr rfl; intro z hz; simp only [a', hz, ↓reduceIte]
    · exact ha1
  have hb'1 : ∑ z ∈ S.erase y, b' z = 1 := by
    trans ∑ z ∈ S.erase y, b z
    · apply Finset.sum_congr rfl; intro z hz; simp only [b', hz, ↓reduceIte]
    · exact hb1
  -- Coefficient of y after substituting x = ∑_{z ∈ S.erase x} a' z • z into y = ∑_{z ∈ S.erase y} b' z • z:
  let c : ℝ := b' x * a' y
  have hc_lt1 : c < 1 := by
    by_contra hge
    push Not at hge
    have hbx1 : b' x = 1 := by nlinarith [ha'0 y, hb'0 x, ha'_le1 y, hb'_le1 x]
    have hbx_mem : x ∈ S.erase y := by
      by_contra hnm; simp only [b', hnm, ↓reduceIte] at hbx1; norm_num at hbx1
    have hb_other : ∀ z ∈ S.erase y, z ≠ x → b' z = 0 := by
      intro z hz hzx
      have hle : b' x + b' z ≤ ∑ u ∈ S.erase y, b' u := by
        have hsub : ({x, z} : Finset (ℝ × ℝ)) ⊆ S.erase y := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hb'0 u)
        simpa [Finset.sum_pair hzx.symm] using this
      linarith [hb'0 z, hb'1]
    have hyx : y = x := by
      rw [← hby', Finset.sum_eq_single x]
      · simp [hbx1]
      · intro z hz hzx; simp [hb_other z hz hzx]
      · intro hnm; exact absurd hbx_mem hnm
    exact hxy hyx.symm
  let T : Finset (ℝ × ℝ) := (S.erase x).erase y
  let w : ℝ × ℝ → ℝ := fun z => (b' z + b' x * a' z) / (1 - c)
  rw [mem_convexHull_finset_iff]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro z _
    exact div_nonneg (add_nonneg (hb'0 z) (mul_nonneg (hb'0 x) (ha'0 z))) (by linarith)
  · -- Sum of weights over T = (S.erase x).erase y equals 1
    have hsum_b : ∑ z ∈ T, b' z = 1 - b' x := by
      by_cases hxS : x ∈ S
      · have hxSy : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, hxS⟩
        have hT : T = (S.erase y).erase x := Finset.erase_right_comm
        rw [hT]
        have := Finset.add_sum_erase (S.erase y) b' hxSy
        linarith [hb'1]
      · have hbx0 : b' x = 0 := by
          have hnm : x ∉ S.erase y := by simp [Finset.mem_erase, hxS]
          simp only [b', hnm, ↓reduceIte]
        have hT : T = S.erase y := by
          dsimp only [T]
          rw [Finset.erase_right_comm, Finset.erase_eq_of_notMem (by simp [hxS])]
        rw [hT, hb'1, hbx0, sub_zero]
    have hsum_a : ∑ z ∈ T, a' z = 1 - a' y := by
      by_cases hySx : y ∈ S.erase x
      · have := Finset.add_sum_erase (S.erase x) a' hySx
        dsimp only [T]
        linarith [ha'1]
      · have hay0 : a' y = 0 := by simp only [a', hySx, ↓reduceIte]
        have hT : T = S.erase x := Finset.erase_eq_of_notMem hySx
        rw [hT, ha'1, hay0, sub_zero]
    dsimp only [w]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_b, hsum_a]
    have hne : (1 : ℝ) - c ≠ 0 := by linarith
    field_simp [hne]
    dsimp only [c]; ring
  · -- Weighted vector sum over T equals y
    have hvec_b : ∑ z ∈ T, b' z • z = y - b' x • x := by
      by_cases hxS : x ∈ S
      · have hxSy : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, hxS⟩
        have hT : T = (S.erase y).erase x := Finset.erase_right_comm
        rw [hT]
        have := Finset.add_sum_erase (S.erase y) (fun z => b' z • z) hxSy
        rw [hby'] at this
        exact eq_sub_of_add_eq' this
      · have hbx0 : b' x = 0 := by
          have hnm : x ∉ S.erase y := by simp [Finset.mem_erase, hxS]
          simp only [b', hnm, ↓reduceIte]
        have hT : T = S.erase y := by
          dsimp only [T]
          rw [Finset.erase_right_comm, Finset.erase_eq_of_notMem (by simp [hxS])]
        rw [hT, hby', hbx0, zero_smul, sub_zero]
    have hvec_a : ∑ z ∈ T, a' z • z = x - a' y • y := by
      by_cases hySx : y ∈ S.erase x
      · have := Finset.add_sum_erase (S.erase x) (fun z => a' z • z) hySx
        rw [hax'] at this
        exact eq_sub_of_add_eq' this
      · have hay0 : a' y = 0 := by simp only [a', hySx, ↓reduceIte]
        have hT : T = S.erase x := Finset.erase_eq_of_notMem hySx
        rw [hT, hax', hay0, zero_smul, sub_zero]
    have h1mc : (1 : ℝ) - c ≠ 0 := by linarith
    have hsmul : ∑ z ∈ T, w z • z = (1 - c)⁻¹ • ((∑ z ∈ T, b' z • z) + b' x • (∑ z ∈ T, a' z • z)) := by
      rw [smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [w]
      rw [div_eq_inv_mul, mul_smul, add_smul, mul_smul, smul_add]
    rw [hsmul, hvec_b, hvec_a, smul_sub, ← mul_smul]
    have hcomb : (y - b' x • x) + (b' x • x - c • y) = (1 - c) • y := by
      rw [sub_smul, one_smul]
      abel
    rw [hcomb, inv_smul_smul₀ h1mc]

lemma convexHull_erase_eq_of_mem {S : Finset (ℝ × ℝ)} {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) :
    convexHull ℝ ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
      convexHull ℝ (S : Set (ℝ × ℝ)) := by
  apply le_antisymm
  · exact convexHull_mono (by exact_mod_cast Finset.erase_subset x S)
  · apply convexHull_min
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; exact hx
      · exact subset_convexHull ℝ _ (by simp [hyx, hy])
    · exact convex_convexHull ℝ _

theorem convexHull_outerLayer_eq (P : Finset (ℝ × ℝ)) :
    convexHull ℝ ((outerLayer P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
      convexHull ℝ (P : Set (ℝ × ℝ)) := by
  classical
  -- Strong induction on (P \ outerLayer P).card: remove one non-extreme point at a time.
  suffices h : ∀ (k : ℕ) (S : Finset (ℝ × ℝ)),
      (S \ outerLayer S).card = k →
      convexHull ℝ ((outerLayer S : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
        convexHull ℝ (S : Set (ℝ × ℝ)) by
    exact h _ P rfl
  intro k
  induction k with
  | zero =>
    intro S h0
    have hsub : S ⊆ outerLayer S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : outerLayer S = S := Finset.Subset.antisymm (outerLayer_subset S) hsub
    rw [heq]
  | succ k ih =>
    intro S hk
    have hne : (S \ outerLayer S).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hx_not_ext : x ∉ outerLayer S := (Finset.mem_sdiff.mp hx).2
    have hx_hull : x ∈ convexHull ℝ ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      unfold outerLayer at hx_not_ext
      rw [Finset.mem_filter] at hx_not_ext
      push Not at hx_not_ext
      exact hx_not_ext hxS
    have hsame_ext : outerLayer (S.erase x) = outerLayer S := by
      ext y
      unfold outerLayer
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hyx, hyS⟩, hy_not⟩
        refine ⟨hyS, ?_⟩
        intro hy_hull
        exact hy_not (mem_convexHull_erase_erase (Ne.symm hyx) hx_hull hy_hull)
      · rintro ⟨hyS, hy_not⟩
        have hyx : y ≠ x := by
          intro h; subst h; exact hy_not hx_hull
        refine ⟨⟨hyx, hyS⟩, ?_⟩
        intro hy_hull
        exact hy_not (convexHull_mono (by
          intro z hz
          simp only [Finset.mem_coe, Finset.mem_erase] at hz ⊢
          exact ⟨hz.1, hz.2.2⟩) hy_hull)
    have hcard : ((S.erase x) \ outerLayer (S.erase x)).card = k := by
      rw [hsame_ext]
      have heq : (S.erase x) \ outerLayer S = (S \ outerLayer S).erase x := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem hx, hk]; rfl
    rw [← hsame_ext, ih (S.erase x) hcard, convexHull_erase_eq_of_mem hx_hull]

/-- If `P` is in general position and has at least one interior point (`P \ outerLayer P` nonempty),
then `outerLayer P` has at least `3` points. -/
theorem card_outerLayer_ge_three {P : Finset (ℝ × ℝ)}
    (hgp : NoThreeCollinear P)
    (hint : (P \ outerLayer P).Nonempty) :
    3 ≤ (outerLayer P).card := by
  rcases hint with ⟨q, hq⟩
  have hqP : q ∈ P := (Finset.mem_sdiff.mp hq).1
  have hq_not : q ∉ outerLayer P := (Finset.mem_sdiff.mp hq).2
  have hq_hull : q ∈ convexHull ℝ ((outerLayer P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    rw [convexHull_outerLayer_eq]
    exact subset_convexHull ℝ _ (by exact_mod_cast hqP)
  by_contra hlt
  push Not at hlt
  have hne : (outerLayer P).Nonempty := outerLayer_nonempty ⟨q, hqP⟩
  have hpos : 1 ≤ (outerLayer P).card := Finset.card_pos.mpr hne
  have hcases : (outerLayer P).card = 1 ∨ (outerLayer P).card = 2 := by omega
  rcases hcases with hc | hc
  · rcases Finset.card_eq_one.mp hc with ⟨a, ha⟩
    rw [ha, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hq_hull
    subst hq_hull
    exact hq_not (by simp [ha])
  · rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, hab_eq⟩
    have haP : a ∈ P := outerLayer_subset P (by simp [hab_eq])
    have hbP : b ∈ P := outerLayer_subset P (by simp [hab_eq])
    have hqa : q ≠ a := fun h => hq_not (by simp [hab_eq, h])
    have hqb : q ≠ b := fun h => hq_not (by simp [hab_eq, h])
    rw [hab_eq] at hq_hull
    rcases mem_convexHull_finset_iff.mp hq_hull with ⟨w, _, hw1, hsum⟩
    rw [Finset.sum_pair hab] at hw1 hsum
    have hcol : orient2d a b q = 0 := by
      rw [← hsum]
      have h1 : (w a • a + w b • b).1 = w a * a.1 + w b * b.1 := by simp [smul_eq_mul]
      have h2 : (w a • a + w b • b).2 = w a * a.2 + w b * b.2 := by simp [smul_eq_mul]
      unfold orient2d
      rw [h1, h2]
      have hwb : w b = 1 - w a := by linarith
      rw [hwb]; ring
    exact hgp a haP b hbP q hqP hab hqa.symm hqb.symm hcol

/-- Recursive peeling of convex-layer sizes `L₁, …, Lᵣ` for a finite planar set `P`. -/
noncomputable def convexLayerSizes (P : Finset (ℝ × ℝ)) : List ℕ :=
  if h : P.Nonempty then
    let A := outerLayer P
    have hlt : (P \ A).card < P.card := by
      have hAne : A.Nonempty := outerLayer_nonempty h
      have hsub : A ⊆ P := outerLayer_subset P
      have hpos : 0 < A.card := Finset.card_pos.mpr hAne
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have hle : A.card ≤ P.card := Finset.card_le_card hsub
      omega
    A.card :: convexLayerSizes (P \ A)
  else
    []
termination_by P.card

lemma convexLayerSizes_sum (P : Finset (ℝ × ℝ)) :
    (convexLayerSizes P).sum = P.card := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    unfold convexLayerSizes
    split_ifs with hP
    · dsimp only
      rw [List.sum_cons]
      have hsub : outerLayer P ⊆ P := outerLayer_subset P
      have hpos : 0 < (outerLayer P).card := Finset.card_pos.mpr (outerLayer_nonempty hP)
      have hle : (outerLayer P).card ≤ P.card := Finset.card_le_card hsub
      have hlt : (P \ outerLayer P).card < n := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
      rw [ih (P \ outerLayer P).card hlt (P \ outerLayer P) rfl,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    · have hempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      subst hempty
      simp at hn ⊢
      omega

lemma convexLayerSizes_valid {P : Finset (ℝ × ℝ)} {k : ℕ}
    (hP : P.Nonempty) (hgp : NoThreeCollinear P) (hnok : NoConvexKGon P k) (hk : 2 ≤ k) :
    ValidLayerSignature P.card k (convexLayerSizes P) := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    unfold convexLayerSizes
    simp only [hP, ↓reduceDIte]
    set A := outerLayer P
    have hAsub : A ⊆ P := outerLayer_subset P
    have hAne : A.Nonempty := outerLayer_nonempty hP
    have hApos : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have hAle : A.card ≤ k - 1 := by
      by_contra hgt
      push Not at hgt
      have hge : k ≤ A.card := by omega
      rcases Finset.exists_subset_card_eq hge with ⟨S, hSA, hScard⟩
      apply hnok S (hSA.trans hAsub) hScard
      intro x hx hmem
      exact outerLayer_inConvexPosition P x (hSA hx) (convexHull_mono (by
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hSA hy.2⟩) hmem)
    by_cases hrem : (P \ A).Nonempty
    · have hAge3 : 3 ≤ A.card := card_outerLayer_ge_three hgp hrem
      have hgp' : NoThreeCollinear (P \ A) := fun p hp q hq r hr =>
        hgp p (Finset.sdiff_subset hp) q (Finset.sdiff_subset hq) r (Finset.sdiff_subset hr)
      have hnok' : NoConvexKGon (P \ A) k := fun S hS =>
        hnok S (hS.trans Finset.sdiff_subset)
      have hlt : (P \ A).card < n := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub]
        have hle := Finset.card_le_card hAsub
        omega
      have hrec := ih (P \ A).card hlt hrem hgp' hnok' rfl
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · rw [List.sum_cons, hrec.2.1, Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub]
        have hle := Finset.card_le_card hAsub
        omega
      · intro i hi
        cases i with
        | zero => exact ⟨hAge3, hAle⟩
        | succ j =>
          simp only [List.length_cons] at hi
          exact hrec.2.2.1 j (by omega)
      · intro _
        have hne_rec : convexLayerSizes (P \ A) ≠ [] := hrec.1
        have hpos_rec : (convexLayerSizes (P \ A)).length > 0 := List.length_pos_of_ne_nil hne_rec
        have hlast_eq : ∀ (xs : List ℕ) (hxs : xs.length > 0),
            (A.card :: xs)[(A.card :: xs).length - 1]'(by simp) = xs[xs.length - 1]'(by omega) := by
          intro xs hxs
          cases xs with
          | nil => simp at hxs
          | cons hd tl => simp
        rw [hlast_eq _ hpos_rec]
        exact hrec.2.2.2 hpos_rec
    · have hempty : P \ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
      have hnil : convexLayerSizes (P \ A) = [] := by
        unfold convexLayerSizes; simp [hempty]
      rw [hnil]
      have hPA : A = P := Finset.Subset.antisymm hAsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · simp [hPA, hn]
      · intro i hi; simp at hi
      · intro _; simp [hApos, hAle]

/-- **Theorem 1.1 (Part 1 — Layer Count and Size Fences at `n = 33, k = 7`):**
Every `33`-point general-position `7`-gon-free planar set `P ⊂ ℝ²` has `6 ≤ r ≤ 11`
convex layers satisfying `ValidLayerSignature 33 7 (convexLayerSizes P)`. -/
theorem thm1_1_layer_bounds {P : Finset (ℝ × ℝ)}
    (hcard : P.card = 33) (hgp : NoThreeCollinear P) (hno7 : NoConvexKGon P 7) :
    ValidLayerSignature 33 7 (convexLayerSizes P) ∧
    6 ≤ (convexLayerSizes P).length ∧ (convexLayerSizes P).length ≤ 11 := by
  have hP : P.Nonempty := Finset.card_pos.mp (by omega)
  have hval : ValidLayerSignature 33 7 (convexLayerSizes P) := by
    rw [← hcard]; exact convexLayerSizes_valid hP hgp hno7 (by omega)
  refine ⟨hval, ?_, ?_⟩
  · -- Sum <= 6 * length => 33 <= 6 * length => 6 <= length
    have hle_sum : ∀ L : List ℕ, (∀ x ∈ L, x ≤ 6) → L.sum ≤ 6 * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.sum_cons, List.length_cons]
        have h1 : hd ≤ 6 := hL hd (by simp)
        have h2 : tl.sum ≤ 6 * tl.length := ih (fun x hx => hL x (by simp [hx]))
        omega
    have hall6 : ∀ x ∈ convexLayerSizes P, x ≤ 6 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      by_cases hlast : i + 1 < (convexLayerSizes P).length
      · exact (hval.2.2.1 i hlast).2
      · have heq : i = (convexLayerSizes P).length - 1 := by omega
        subst heq
        exact (hval.2.2.2 (by omega)).2
    have h6 := hle_sum (convexLayerSizes P) hall6
    rw [hval.2.1] at h6
    omega
  · -- Sum >= 3 * (length - 1) + 1 => 33 >= 3 * length - 2 => length <= 11
    have hge_sum : ∀ L : List ℕ, L ≠ [] →
        (∀ i : ℕ, (h : i + 1 < L.length) → 3 ≤ L[i]'(by omega)) →
        (∀ h : L.length > 0, 1 ≤ L[L.length - 1]'(by omega)) →
        3 * (L.length - 1) + 1 ≤ L.sum := by
      intro L
      induction L with
      | nil => intro h; exact absurd rfl h
      | cons hd tl ih =>
        intro _ hpre hlast
        cases tl with
        | nil =>
          simp only [List.length_singleton, Nat.sub_self, mul_zero, zero_add, List.sum_singleton]
          exact hlast (by simp)
        | cons hd2 tl2 =>
          have hhd : 3 ≤ hd := hpre 0 (by simp)
          have htl := ih (List.cons_ne_nil _ _)
            (fun i hi => hpre (i + 1) (by simpa using hi))
            (fun _ => by
              have := hlast (by simp)
              simpa using this)
          simp only [List.length_cons, List.sum_cons] at htl ⊢
          omega
    have h3 := hge_sum (convexLayerSizes P) hval.1
      (fun i hi => (hval.2.2.1 i hi).1)
      (fun h => (hval.2.2.2 h).1)
    rw [hval.2.1] at h3
    omega

/-! ### 3. Theorem 1.1 (Part 2) & Corollary 1.3 Counts: Exact Bijective DP Enumeration -/

/-- Exact DP counting lists of length `len` summing to `s` with entries in `{3, 4, 5, 6}`
except the last entry in `{1..6}` (when `minLast = 1`) or `{3..6}` (when `minLast = 3`),
with optional weighting for inner-`6`-gon and Dumitru sub-cube counts. -/
def dpSigs (minLast : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, s => if minLast ≤ s ∧ s ≤ 6 then 1 else 0
  | len + 2, s =>
      (if 3 ≤ s then dpSigs minLast (len + 1) (s - 3) else 0) +
      (if 4 ≤ s then dpSigs minLast (len + 1) (s - 4) else 0) +
      (if 5 ≤ s then dpSigs minLast (len + 1) (s - 5) else 0) +
      (if 6 ≤ s then dpSigs minLast (len + 1) (s - 6) else 0)

/-- Exact DP counting valid tail suffixes (length `len`, sum `s`, entries in `{3,4,5}` except
last in `[minLast, 5]`) that have NO `6` anywhere in the tail (for inner-`6`-gon count). -/
def dpNoSixTail (minLast : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, s => if minLast ≤ s ∧ s ≤ 5 then 1 else 0
  | len + 2, s =>
      (if 3 ≤ s then dpNoSixTail minLast (len + 1) (s - 3) else 0) +
      (if 4 ≤ s then dpNoSixTail minLast (len + 1) (s - 4) else 0) +
      (if 5 ≤ s then dpNoSixTail minLast (len + 1) (s - 5) else 0)

/-- Number of length-`r` (`r ≥ 2`) valid signatures of sum `s` with NO inner `6`-gon
(first layer `h₁ ∈ {3, 4, 5, 6}`, remaining `r - 1` layers in `{3, 4, 5}` / `[minLast, 5]`). -/
def countNoInnerSix (minLast r s : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 => if minLast ≤ s ∧ s ≤ 6 then 1 else 0
  | r' + 1 =>
      (if 3 ≤ s then dpNoSixTail minLast r' (s - 3) else 0) +
      (if 4 ≤ s then dpNoSixTail minLast r' (s - 4) else 0) +
      (if 5 ≤ s then dpNoSixTail minLast r' (s - 5) else 0) +
      (if 6 ≤ s then dpNoSixTail minLast r' (s - 6) else 0)

/-- Number of length-`r` valid signatures of sum `s` WITH at least one inner `6`-gon. -/
def countWithInnerSix (minLast r s : ℕ) : ℕ :=
  dpSigs minLast r s - countNoInnerSix minLast r s

/-- Weighted DP for Dumitru sub-cubes `∑ ∏_{i ≥ 1} wt(hᵢ)` over tail suffixes of length `len`,
sum `s`, all entries in `{3, 4, 5, 6}` (`wt6 = 5` for total sub-cubes, `wt6 = 4` for `wᵢ ≠ 5`
survivors). -/
def dpSubcubeTail (wt6 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, s =>
      if s == 3 then 2 else if s == 4 then 3 else if s == 5 then 4 else if s == 6 then wt6 else 0
  | len + 2, s =>
      (if 3 ≤ s then 2 * dpSubcubeTail wt6 (len + 1) (s - 3) else 0) +
      (if 4 ≤ s then 3 * dpSubcubeTail wt6 (len + 1) (s - 4) else 0) +
      (if 5 ≤ s then 4 * dpSubcubeTail wt6 (len + 1) (s - 5) else 0) +
      (if 6 ≤ s then wt6 * dpSubcubeTail wt6 (len + 1) (s - 6) else 0)

/-- Sum of `∏_{i ≥ 1} wt(hᵢ)` over all `H = 33` (`hᵣ ≥ 3`) length-`r` templates of sum `s`. -/
def countSubcubes (wt6 r s : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 => if 3 ≤ s ∧ s ≤ 6 then 1 else 0
  | r' + 1 =>
      (if 3 ≤ s then dpSubcubeTail wt6 r' (s - 3) else 0) +
      (if 4 ≤ s then dpSubcubeTail wt6 r' (s - 4) else 0) +
      (if 5 ≤ s then dpSubcubeTail wt6 r' (s - 5) else 0) +
      (if 6 ≤ s then dpSubcubeTail wt6 r' (s - 6) else 0)

/-- Exact computable generator of all lists of length `len` summing to `s` with non-last entries
in `[3, maxH]` and last entry in `[minLast, maxH]`. -/
def genComps (minLast maxH : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | 1, s => if minLast ≤ s ∧ s ≤ maxH then [[s]] else []
  | len + 2, s =>
      (List.range' 3 (maxH - 2)).flatMap fun h =>
        if h ≤ s then (genComps minLast maxH (len + 1) (s - h)).map (h :: ·) else []

lemma genComps_nodup (minLast maxH len s : ℕ) :
    (genComps minLast maxH len s).Nodup := by
  induction len generalizing s with
  | zero => simp [genComps]
  | succ len ih =>
    cases len with
    | zero =>
      simp only [genComps]
      split_ifs <;> simp
    | succ k =>
      simp only [genComps]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro h _
        split_ifs
        · exact (ih (s - h)).map (fun _ _ heq => List.cons.inj heq |>.2)
        · exact List.nodup_nil
      · refine (List.nodup_range' (s := 3) (n := maxH - 2)).imp_of_mem ?_
        intro a _ b _ hab L hLa hLb
        dsimp only at hLa hLb
        split_ifs at hLa hLb
        · rcases List.mem_map.mp hLa with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hLb with ⟨_, _, heq⟩
          exact hab (List.cons.inj heq).1.symm
        · simp at hLb
        · simp at hLa
        · simp at hLa

lemma mem_genComps_iff {minLast maxH len s : ℕ} (_hmin : minLast ≤ maxH) (h3 : 3 ≤ maxH)
    {L : List ℕ} :
    L ∈ genComps minLast maxH len s ↔
      L.length = len ∧ L ≠ [] ∧ L.sum = s ∧
      (∀ i : ℕ, (h : i + 1 < L.length) → 3 ≤ L[i]'(by omega) ∧ L[i]'(by omega) ≤ maxH) ∧
      (∀ h : L.length > 0, minLast ≤ L[L.length - 1]'(by omega) ∧ L[L.length - 1]'(by omega) ≤ maxH) := by
  induction len generalizing s L with
  | zero =>
    simp only [genComps, List.not_mem_nil, false_iff]
    rintro ⟨hlen, hne, _⟩
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  | succ len ih =>
    cases len with
    | zero =>
      simp only [genComps]
      split_ifs with hs
      · simp only [List.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨rfl, List.cons_ne_nil _ _, by simp, fun i hi => by simp at hi, fun _ => by simpa using hs⟩
        · rintro ⟨hlen, _, hsum, _, _⟩
          cases L with
          | nil => simp at hlen
          | cons hd tl =>
            cases tl with
            | nil => simp at hsum; subst hsum; rfl
            | cons _ _ => simp at hlen
      · simp only [List.not_mem_nil, false_iff]
        rintro ⟨hlen, _, hsum, _, hlast⟩
        cases L with
        | nil => simp at hlen
        | cons hd tl =>
          cases tl with
          | nil =>
            simp at hsum
            have := hlast (by simp)
            simp [hsum] at this
            exact hs this
          | cons _ _ => simp at hlen
    | succ k =>
      simp only [genComps, List.mem_flatMap, List.mem_range']
      constructor
      · rintro ⟨h, ⟨_, hh_hi⟩, hmem⟩
        split_ifs at hmem with hle
        · rcases List.mem_map.mp hmem with ⟨tl, htl, rfl⟩
          have hrec := (ih (s := s - h) (L := tl)).mp htl
          have hh3 : 3 ≤ h := by omega
          have hhM : h ≤ maxH := by omega
          refine ⟨by simp [hrec.1], List.cons_ne_nil _ _, by simp [hrec.2.2.1]; omega, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact ⟨hh3, hhM⟩
            | succ j => exact hrec.2.2.2.1 j (by simpa using hi)
          · intro _
            have hne_tl : tl ≠ [] := hrec.2.1
            have hpos_tl : tl.length > 0 := List.length_pos_of_ne_nil hne_tl
            have heq : (h :: tl)[(h :: tl).length - 1]'(by simp) = tl[tl.length - 1]'(by omega) := by
              cases tl with
              | nil => exact absurd rfl hne_tl
              | cons _ _ => simp
            rw [heq]
            exact hrec.2.2.2.2 hpos_tl
        · simp at hmem
      · rintro ⟨hlen, _, hsum, hpre, hlast⟩
        cases L with
        | nil => simp at hlen
        | cons hd tl =>
          have hhd : 3 ≤ hd ∧ hd ≤ maxH := by simpa using hpre 0 (by simp [hlen])
          have htl_len : tl.length = k + 1 := by simp at hlen; exact hlen
          have htl_ne : tl ≠ [] := List.ne_nil_of_length_eq_add_one htl_len
          have hhd_le : hd ≤ s := by simp at hsum; omega
          refine ⟨hd, ⟨hd - 3, by omega, by omega⟩, ?_⟩
          simp only [hhd_le, ↓reduceIte, List.mem_map]
          refine ⟨tl, (ih (s := s - hd) (L := tl)).mpr ?_, rfl⟩
          refine ⟨htl_len, htl_ne, by simp at hsum; omega, ?_, ?_⟩
          · intro i hi; exact hpre (i + 1) (by simpa using hi)
          · intro _
            have heq : (hd :: tl)[(hd :: tl).length - 1]'(by simp) = tl[tl.length - 1]'(by omega) := by
              cases tl with
              | nil => exact absurd rfl htl_ne
              | cons _ _ => simp
            rw [← heq]
            exact hlast (by simp)

lemma genComps_length_eq_dpSigs (minLast len s : ℕ) :
    (genComps minLast 6 len s).length = dpSigs minLast len s := by
  induction len generalizing s with
  | zero => simp [genComps, dpSigs]
  | succ len ih =>
    cases len with
    | zero =>
      simp only [genComps, dpSigs]
      split_ifs <;> simp
    | succ k =>
      have hrange : List.range' 3 (6 - 2) = [3, 4, 5, 6] := by decide
      simp only [genComps, dpSigs, hrange, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]
      repeat (split_ifs <;> simp [List.length_map, ih])
      all_goals omega

lemma genComps_length_eq_dpNoSixTail (minLast len s : ℕ) :
    (genComps minLast 5 len s).length = dpNoSixTail minLast len s := by
  induction len generalizing s with
  | zero => simp [genComps, dpNoSixTail]
  | succ len ih =>
    cases len with
    | zero =>
      simp only [genComps, dpNoSixTail]
      split_ifs <;> simp
    | succ k =>
      have hrange : List.range' 3 (5 - 2) = [3, 4, 5] := by decide
      simp only [genComps, dpNoSixTail, hrange, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append]
      repeat (split_ifs <;> simp [List.length_map, ih])
      all_goals omega

lemma genComps_noInnerSix_length {minLast r s : ℕ} (hmin5 : minLast ≤ 5) (hr : 2 ≤ r) :
    ((genComps minLast 6 r s).filter (fun L => !hasInnerSixGon L)).length =
      countNoInnerSix minLast r s := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hrange : List.range' 3 (6 - 2) = [3, 4, 5, 6] := by decide
  have hfilt : ∀ (t : ℕ),
      ((genComps minLast 6 (r' + 1) t).filter (fun L => !L.any (· == 6))).length =
        dpNoSixTail minLast (r' + 1) t := by
    intro t
    rw [← genComps_length_eq_dpNoSixTail]
    have hperm : ((genComps minLast 6 (r' + 1) t).filter (fun L => !L.any (· == 6))).Perm
        (genComps minLast 5 (r' + 1) t) := by
      rw [List.perm_ext_iff_of_nodup
        ((genComps_nodup minLast 6 (r' + 1) t).filter _)
        (genComps_nodup minLast 5 (r' + 1) t)]
      intro L
      rw [List.mem_filter, mem_genComps_iff (by omega) (by omega), mem_genComps_iff hmin5 (by omega)]
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      constructor
      · rintro ⟨⟨hlen, hne, hsum, hpre, hlast⟩, hno6⟩
        refine ⟨hlen, hne, hsum, ?_, ?_⟩
        · intro i hi
          have h1 := hpre i hi
          have h2 := hno6 L[i] (List.getElem_mem _)
          omega
        · intro hpos
          have h1 := hlast hpos
          have h2 := hno6 L[L.length - 1] (List.getElem_mem _)
          omega
      · rintro ⟨hlen, hne, hsum, hpre, hlast⟩
        refine ⟨⟨hlen, hne, hsum,
          fun i hi => ⟨(hpre i hi).1, by have := (hpre i hi).2; omega⟩,
          fun hpos => ⟨(hlast hpos).1, by have := (hlast hpos).2; omega⟩⟩, ?_⟩
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        by_cases hlt : i + 1 < L.length
        · have := (hpre i hlt).2; omega
        · have heq : i = L.length - 1 := by omega
          subst heq
          have := (hlast (by omega)).2; omega
    exact hperm.length_eq
  have hstep : ∀ (h : ℕ),
      (((if h ≤ s then (genComps minLast 6 (r' + 1) (s - h)).map (h :: ·) else []).filter
        (fun L => !hasInnerSixGon L)).length) =
      if h ≤ s then dpNoSixTail minLast (r' + 1) (s - h) else 0 := by
    intro h
    split_ifs with hle
    · rw [List.filter_map, List.length_map]
      have hfun : ((fun L => !hasInnerSixGon L) ∘ (h :: ·)) = (fun L => !L.any (· == 6)) := by
        funext tl; rfl
      rw [hfun]
      exact hfilt (s - h)
    · rfl
  simp only [genComps, countNoInnerSix, hrange, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filter_append, List.length_append, hstep]
  omega

lemma genComps_withInnerSix_length {minLast r s : ℕ} (hmin5 : minLast ≤ 5) (hr : 2 ≤ r) :
    ((genComps minLast 6 r s).filter hasInnerSixGon).length = countWithInnerSix minLast r s := by
  have htot := genComps_length_eq_dpSigs minLast r s
  have hno := genComps_noInnerSix_length hmin5 hr (s := s)
  have hpart : ((genComps minLast 6 r s).filter hasInnerSixGon).length +
      ((genComps minLast 6 r s).filter (fun L => !hasInnerSixGon L)).length =
      (genComps minLast 6 r s).length := by
    induction (genComps minLast 6 r s) with
    | nil => simp
    | cons hd tl ih =>
      cases h : hasInnerSixGon hd <;> simp [h] <;> omega
  unfold countWithInnerSix
  omega

/-- Product weight over a tail list (`wt6 = 5` for `h - 1`, `wt6 = 4` for `if h == 6 then 4 else h - 1`). -/
def tailWeight (wt6 : ℕ) (L : List ℕ) : ℕ :=
  L.foldl (fun acc h => acc * (if h == 6 then wt6 else h - 1)) 1

lemma tailWeight_cons (wt6 h : ℕ) (tl : List ℕ) :
    tailWeight wt6 (h :: tl) = (if h == 6 then wt6 else h - 1) * tailWeight wt6 tl := by
  unfold tailWeight
  have hfold : ∀ (init : ℕ) (xs : List ℕ),
      xs.foldl (fun acc x => acc * (if x == 6 then wt6 else x - 1)) init =
        init * xs.foldl (fun acc x => acc * (if x == 6 then wt6 else x - 1)) 1 := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, one_mul]
      rw [ih (init * _), ih (if x == 6 then wt6 else x - 1), mul_assoc]
  simp only [List.foldl_cons, one_mul]
  exact hfold _ tl

lemma genComps_tailWeight_sum (wt6 len s : ℕ) :
    ((genComps 3 6 len s).map (tailWeight wt6)).sum = dpSubcubeTail wt6 len s := by
  induction len generalizing s with
  | zero => simp [genComps, dpSubcubeTail]
  | succ len ih =>
    cases len with
    | zero =>
      simp only [genComps, dpSubcubeTail]
      by_cases h3 : s = 3
      · subst h3; simp [tailWeight]
      · by_cases h4 : s = 4
        · subst h4; simp [tailWeight]
        · by_cases h5 : s = 5
          · subst h5; simp [tailWeight]
          · by_cases h6 : s = 6
            · subst h6; simp [tailWeight]
            · have hnot : ¬ (3 ≤ s ∧ s ≤ 6) := by omega
              simp [hnot, h3, h4, h5, h6]
    | succ k =>
      have hrange : List.range' 3 (6 - 2) = [3, 4, 5, 6] := by decide
      have hbranch : ∀ (h : ℕ),
          ((if h ≤ s then (genComps 3 6 (k + 1) (s - h)).map (h :: ·) else []).map
            (tailWeight wt6)).sum =
          if h ≤ s then (if h == 6 then wt6 else h - 1) * dpSubcubeTail wt6 (k + 1) (s - h) else 0 := by
        intro h
        by_cases hle : h ≤ s
        · simp only [hle, ↓reduceIte, List.map_map, ← ih (s - h)]
          have hmul : ∀ (c : ℕ) (xs : List ℕ), (xs.map (c * ·)).sum = c * xs.sum := by
            intro c xs; induction xs with
            | nil => simp
            | cons a as iha => simp [iha, mul_add]
          have hcomp : (tailWeight wt6 ∘ (h :: ·)) =
              ((fun v => (if h == 6 then wt6 else h - 1) * v) ∘ tailWeight wt6) := by
            funext tl; exact tailWeight_cons wt6 h tl
          rw [hcomp, ← List.map_map, hmul]
        · simp [hle]
      simp only [genComps, dpSubcubeTail, hrange, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_append, List.sum_append, hbranch]
      simp only [beq_iff_eq, show ¬(3 = 6) by decide, show ¬(4 = 6) by decide,
        show ¬(5 = 6) by decide, ↓reduceIte]
      norm_num
      omega

lemma genComps_subcubes_sum (wt6 r s : ℕ) (hr : 2 ≤ r) :
    ((genComps 3 6 r s).map (fun L => match L with | [] => 0 | _ :: tl => tailWeight wt6 tl)).sum =
      countSubcubes wt6 r s := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hrange : List.range' 3 (6 - 2) = [3, 4, 5, 6] := by decide
  have hbranch : ∀ (h : ℕ),
      ((if h ≤ s then (genComps 3 6 (r' + 1) (s - h)).map (h :: ·) else []).map
        (fun L => match L with | [] => 0 | _ :: tl => tailWeight wt6 tl)).sum =
      if h ≤ s then dpSubcubeTail wt6 (r' + 1) (s - h) else 0 := by
    intro h
    by_cases hle : h ≤ s
    · simp only [hle, ↓reduceIte, List.map_map]
      have hfun : ((fun L => match L with | [] => 0 | _ :: tl => tailWeight wt6 tl) ∘ (h :: ·)) =
          tailWeight wt6 := by funext tl; rfl
      rw [hfun]
      exact genComps_tailWeight_sum wt6 (r' + 1) (s - h)
    · simp [hle]
  simp only [genComps, countSubcubes, hrange, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.sum_append, hbranch]
  omega

/-- Safe array index defaulting to `0` (reduces cleanly via `Array.getElem_ofFn`). -/
def getOr0 (a : Array ℕ) (i : ℕ) : ℕ :=
  if h : i < a.size then a[i] else 0

/-- Fast bottom-up 1D DP step: given counts `row[s]` for length `len`, return counts for
length `len + 1` with step weights `(w3, w4, w5, w6)` for sums `0..maxS`. -/
def dpStep (w3 w4 w5 w6 maxS : ℕ) (row : Array ℕ) : Array ℕ :=
  Array.ofFn (n := maxS + 1) fun s =>
    let sv := s.val
    (if 3 ≤ sv then w3 * getOr0 row (sv - 3) else 0) +
    (if 4 ≤ sv then w4 * getOr0 row (sv - 4) else 0) +
    (if 5 ≤ sv then w5 * getOr0 row (sv - 5) else 0) +
    (if 6 ≤ sv then w6 * getOr0 row (sv - 6) else 0)

def dpIter (w3 w4 w5 w6 maxS : ℕ) (init : Array ℕ) : ℕ → Array ℕ
  | 0 => init
  | k + 1 => dpStep w3 w4 w5 w6 maxS (dpIter w3 w4 w5 w6 maxS init k)

lemma dpStep_getOr0 (w3 w4 w5 w6 maxS : ℕ) (row : Array ℕ) {s : ℕ} (hs : s ≤ maxS) :
    getOr0 (dpStep w3 w4 w5 w6 maxS row) s =
      (if 3 ≤ s then w3 * getOr0 row (s - 3) else 0) +
      (if 4 ≤ s then w4 * getOr0 row (s - 4) else 0) +
      (if 5 ≤ s then w5 * getOr0 row (s - 5) else 0) +
      (if 6 ≤ s then w6 * getOr0 row (s - 6) else 0) := by
  simp only [getOr0, dpStep, Array.size_ofFn, show s < maxS + 1 by omega, ↓reduceDIte,
    Array.getElem_ofFn]

lemma dpSigs_eq_dpIter (minLast maxS : ℕ) :
    ∀ len s, s ≤ maxS →
      dpSigs minLast (len + 1) s =
        getOr0 (dpIter 1 1 1 1 maxS
          (Array.ofFn (n := maxS + 1) fun t => if minLast ≤ t.val ∧ t.val ≤ 6 then 1 else 0)
          len) s := by
  intro len
  induction len with
  | zero =>
    intro s hs
    simp [dpSigs, dpIter, getOr0, show s < maxS + 1 by omega]
  | succ k ih =>
    intro s hs
    rw [dpIter, dpStep_getOr0 1 1 1 1 maxS _ hs]
    simp only [dpSigs, one_mul]
    congr 1; congr 1; congr 1
    · split_ifs with h3
      · exact ih (s - 3) (by omega)
      · rfl
    · split_ifs with h4
      · exact ih (s - 4) (by omega)
      · rfl
    · split_ifs with h5
      · exact ih (s - 5) (by omega)
      · rfl
    · split_ifs with h6
      · exact ih (s - 6) (by omega)
      · rfl

lemma dpNoSixTail_eq_dpIter (minLast maxS : ℕ) :
    ∀ len s, s ≤ maxS →
      dpNoSixTail minLast (len + 1) s =
        getOr0 (dpIter 1 1 1 0 maxS
          (Array.ofFn (n := maxS + 1) fun t => if minLast ≤ t.val ∧ t.val ≤ 5 then 1 else 0)
          len) s := by
  intro len
  induction len with
  | zero =>
    intro s hs
    simp [dpNoSixTail, dpIter, getOr0, show s < maxS + 1 by omega]
  | succ k ih =>
    intro s hs
    rw [dpIter, dpStep_getOr0 1 1 1 0 maxS _ hs]
    simp only [dpNoSixTail, one_mul, zero_mul, ite_self, add_zero]
    congr 1; congr 1
    · split_ifs with h3
      · exact ih (s - 3) (by omega)
      · rfl
    · split_ifs with h4
      · exact ih (s - 4) (by omega)
      · rfl
    · split_ifs with h5
      · exact ih (s - 5) (by omega)
      · rfl

lemma dpSubcubeTail_eq_dpIter (wt6 maxS : ℕ) :
    ∀ len s, s ≤ maxS →
      dpSubcubeTail wt6 (len + 1) s =
        getOr0 (dpIter 2 3 4 wt6 maxS
          (Array.ofFn (n := maxS + 1) fun t =>
            if t.val == 3 then 2 else if t.val == 4 then 3
            else if t.val == 5 then 4 else if t.val == 6 then wt6 else 0)
          len) s := by
  intro len
  induction len with
  | zero =>
    intro s hs
    simp [dpSubcubeTail, dpIter, getOr0, show s < maxS + 1 by omega]
  | succ k ih =>
    intro s hs
    rw [dpIter, dpStep_getOr0 2 3 4 wt6 maxS _ hs]
    simp only [dpSubcubeTail]
    congr 1; congr 1; congr 1
    · split_ifs with h3
      · rw [ih (s - 3) (by omega)]
      · rfl
    · split_ifs with h4
      · rw [ih (s - 4) (by omega)]
      · rfl
    · split_ifs with h5
      · rw [ih (s - 5) (by omega)]
      · rfl
    · split_ifs with h6
      · rw [ih (s - 6) (by omega)]
      · rfl

def countNoInnerSixFast (minLast r s : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 => if minLast ≤ s ∧ s ≤ 6 then 1 else 0
  | r' + 2 =>
      let row := dpIter 1 1 1 0 s
        (Array.ofFn (n := s + 1) fun t => if minLast ≤ t.val ∧ t.val ≤ 5 then 1 else 0) r'
      (if 3 ≤ s then getOr0 row (s - 3) else 0) +
      (if 4 ≤ s then getOr0 row (s - 4) else 0) +
      (if 5 ≤ s then getOr0 row (s - 5) else 0) +
      (if 6 ≤ s then getOr0 row (s - 6) else 0)

lemma countNoInnerSix_eq_fast (minLast r s : ℕ) :
    countNoInnerSix minLast r s = countNoInnerSixFast minLast r s := by
  cases r with
  | zero => rfl
  | succ r' =>
    cases r' with
    | zero => rfl
    | succ r'' =>
      simp only [countNoInnerSix, countNoInnerSixFast]
      congr 1; congr 1; congr 1
      · split_ifs with h3
        · exact dpNoSixTail_eq_dpIter minLast s r'' (s - 3) (by omega)
        · rfl
      · split_ifs with h4
        · exact dpNoSixTail_eq_dpIter minLast s r'' (s - 4) (by omega)
        · rfl
      · split_ifs with h5
        · exact dpNoSixTail_eq_dpIter minLast s r'' (s - 5) (by omega)
        · rfl
      · split_ifs with h6
        · exact dpNoSixTail_eq_dpIter minLast s r'' (s - 6) (by omega)
        · rfl

def countSubcubesFast (wt6 r s : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 => if 3 ≤ s ∧ s ≤ 6 then 1 else 0
  | r' + 2 =>
      let row := dpIter 2 3 4 wt6 s
        (Array.ofFn (n := s + 1) fun t =>
          if t.val == 3 then 2 else if t.val == 4 then 3
          else if t.val == 5 then 4 else if t.val == 6 then wt6 else 0) r'
      (if 3 ≤ s then getOr0 row (s - 3) else 0) +
      (if 4 ≤ s then getOr0 row (s - 4) else 0) +
      (if 5 ≤ s then getOr0 row (s - 5) else 0) +
      (if 6 ≤ s then getOr0 row (s - 6) else 0)

lemma countSubcubes_eq_fast (wt6 r s : ℕ) :
    countSubcubes wt6 r s = countSubcubesFast wt6 r s := by
  cases r with
  | zero => rfl
  | succ r' =>
    cases r' with
    | zero => rfl
    | succ r'' =>
      simp only [countSubcubes, countSubcubesFast]
      congr 1; congr 1; congr 1
      · split_ifs with h3
        · exact dpSubcubeTail_eq_dpIter wt6 s r'' (s - 3) (by omega)
        · rfl
      · split_ifs with h4
        · exact dpSubcubeTail_eq_dpIter wt6 s r'' (s - 4) (by omega)
        · rfl
      · split_ifs with h5
        · exact dpSubcubeTail_eq_dpIter wt6 s r'' (s - 5) (by omega)
        · rfl
      · split_ifs with h6
        · exact dpSubcubeTail_eq_dpIter wt6 s r'' (s - 6) (by omega)
        · rfl

/-- **Theorem 1.1 (Part 2 — Exact 33-Point Convex-Layer Census & Sub-Cube Counts):**
Exact counts across all valid 33-point 7-gon-free layer compositions (`r = 6..11`),
Dumitru `H = 33` templates (`hᵣ ≥ 3`), inner-`6`-gon fractions, and `wᵢ = 5` eliminated
sub-cubes. -/
theorem thm1_1_census_33 :
    -- Per-r valid signatures (r = 6..11) and total 22,765:
    (dpSigs 1 6 33, dpSigs 1 7 33, dpSigs 1 8 33, dpSigs 1 9 33, dpSigs 1 10 33, dpSigs 1 11 33) =
      (56, 2254, 9584, 8893, 1912, 66) ∧
    (dpSigs 1 6 33 + dpSigs 1 7 33 + dpSigs 1 8 33 + dpSigs 1 9 33 + dpSigs 1 10 33 + dpSigs 1 11 33) = 22765 ∧
    -- Per-r Dumitru H = 33 (hᵣ ≥ 3) templates (r = 6..11) and total 10,121:
    (dpSigs 3 6 33, dpSigs 3 7 33, dpSigs 3 8 33, dpSigs 3 9 33, dpSigs 3 10 33, dpSigs 3 11 33) =
      (56, 1918, 5328, 2598, 220, 1) ∧
    (dpSigs 3 6 33 + dpSigs 3 7 33 + dpSigs 3 8 33 + dpSigs 3 9 33 + dpSigs 3 10 33 + dpSigs 3 11 33) = 10121 ∧
    -- Inner-6-gon counts: 6,792 of 10,121 (H = 33) and 15,026 of 22,765 (8,234 with hᵣ ∈ {1, 2}):
    (countWithInnerSix 3 6 33 + countWithInnerSix 3 7 33 + countWithInnerSix 3 8 33 +
     countWithInnerSix 3 9 33 + countWithInnerSix 3 10 33 + countWithInnerSix 3 11 33) = 6792 ∧
    (countWithInnerSix 1 6 33 + countWithInnerSix 1 7 33 + countWithInnerSix 1 8 33 +
     countWithInnerSix 1 9 33 + countWithInnerSix 1 10 33 + countWithInnerSix 1 11 33) = 15026 ∧
    -- Dumitru H = 33 non-zero sub-cubes (20,342,705) and wᵢ = 5 zero-SAT eliminations (3,748,896):
    (countSubcubes 5 6 33 + countSubcubes 5 7 33 + countSubcubes 5 8 33 +
     countSubcubes 5 9 33 + countSubcubes 5 10 33 + countSubcubes 5 11 33) = 20342705 ∧
    ((countSubcubes 5 6 33 - countSubcubes 4 6 33) +
     (countSubcubes 5 7 33 - countSubcubes 4 7 33) +
     (countSubcubes 5 8 33 - countSubcubes 4 8 33) +
     (countSubcubes 5 9 33 - countSubcubes 4 9 33) +
     (countSubcubes 5 10 33 - countSubcubes 4 10 33) +
     (countSubcubes 5 11 33 - countSubcubes 4 11 33)) = 3748896 := by
  simp only [countWithInnerSix, countNoInnerSix_eq_fast, countSubcubes_eq_fast]
  simp only [
    dpSigs_eq_dpIter 1 33 5 33 le_rfl, dpSigs_eq_dpIter 1 33 6 33 le_rfl,
    dpSigs_eq_dpIter 1 33 7 33 le_rfl, dpSigs_eq_dpIter 1 33 8 33 le_rfl,
    dpSigs_eq_dpIter 1 33 9 33 le_rfl, dpSigs_eq_dpIter 1 33 10 33 le_rfl,
    dpSigs_eq_dpIter 3 33 5 33 le_rfl, dpSigs_eq_dpIter 3 33 6 33 le_rfl,
    dpSigs_eq_dpIter 3 33 7 33 le_rfl, dpSigs_eq_dpIter 3 33 8 33 le_rfl,
    dpSigs_eq_dpIter 3 33 9 33 le_rfl, dpSigs_eq_dpIter 3 33 10 33 le_rfl]
  decide +kernel

/-! ### 4. Theorem 1.2: Supporting-Chord and Far-Chain Visibility Bounds in `ℝ²` -/

/-- **Theorem 1.2 (Part 1 — Supporting-Chord Bound in `ℝ²`):**
For any `k ≥ 4`, general-position `k`-gon-free finite set `P ⊂ ℝ²`, outer layer
`A = outerLayer P`, and distinct interior points `u, v ∈ P \ A`, the line `ℓ(u, v)`
partitions `A` into `A⁺ = {x ∈ A | orient2d u v x > 0}` and
`A⁻ = {x ∈ A | orient2d u v x < 0}` with `1 ≤ |A⁺| ≤ k - 3` and `1 ≤ |A⁻| ≤ k - 3`. -/
theorem thm1_2_supporting_chord {P : Finset (ℝ × ℝ)} {k : ℕ} {u v : ℝ × ℝ}
    (hk : 4 ≤ k) (hgp : NoThreeCollinear P) (hnok : NoConvexKGon P k)
    (hu : u ∈ P \ outerLayer P) (hv : v ∈ P \ outerLayer P) (huv : u ≠ v) :
    let A := outerLayer P
    let Apos := A.filter (fun x => 0 < orient2d u v x)
    let Aneg := A.filter (fun x => orient2d u v x < 0)
    Apos.card + Aneg.card = A.card ∧
    1 ≤ Apos.card ∧ Apos.card ≤ k - 3 ∧
    1 ≤ Aneg.card ∧ Aneg.card ≤ k - 3 := by
  intro A Apos Aneg
  have huP : u ∈ P := (Finset.mem_sdiff.mp hu).1
  have hu_notA : u ∉ A := (Finset.mem_sdiff.mp hu).2
  have hvP : v ∈ P := (Finset.mem_sdiff.mp hv).1
  have hv_notA : v ∉ A := (Finset.mem_sdiff.mp hv).2
  have hAsub : A ⊆ P := outerLayer_subset P
  have hnz : ∀ x ∈ A, orient2d u v x ≠ 0 := by
    intro x hx
    exact hgp u huP v hvP x (hAsub hx) huv (fun h => hu_notA (h ▸ hx)) (fun h => hv_notA (h ▸ hx))
  have hpart : Apos.card + Aneg.card = A.card := by
    have hdisj : Disjoint Apos Aneg := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by linarith)
    have hunion : Apos ∪ Aneg = A := by
      ext x
      simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases lt_or_gt_of_ne (hnz x hx) with hlt | hgt
        · exact Or.inr ⟨hx, hlt⟩
        · exact Or.inl ⟨hx, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hu_hull : u ∈ convexHull ℝ (A : Set (ℝ × ℝ)) := by
    rw [convexHull_outerLayer_eq]
    exact subset_convexHull ℝ _ (by exact_mod_cast huP)
  have hpos_ne : 1 ≤ Apos.card := by
    by_contra h0
    have hempty : Apos = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall_neg : ∀ x ∈ A, orient2d u v x < 0 := by
      intro x hx
      rcases lt_or_gt_of_ne (hnz x hx) with hlt | hgt
      · exact hlt
      · exfalso
        have : x ∈ Apos := Finset.mem_filter.mpr ⟨hx, hgt⟩
        simp [hempty] at this
    have hu_neg := orient2d_neg_of_mem_convexHull hu_hull hall_neg
    rw [orient2d_self_left] at hu_neg
    linarith
  have hneg_ne : 1 ≤ Aneg.card := by
    by_contra h0
    have hempty : Aneg = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall_pos : ∀ x ∈ A, 0 < orient2d u v x := by
      intro x hx
      rcases lt_or_gt_of_ne (hnz x hx) with hlt | hgt
      · exfalso
        have : x ∈ Aneg := Finset.mem_filter.mpr ⟨hx, hlt⟩
        simp [hempty] at this
      · exact hgt
    have hu_pos := orient2d_pos_of_mem_convexHull hu_hull hall_pos
    rw [orient2d_self_left] at hu_pos
    linarith
  -- Helper: Aneg ∪ {u, v} (and symmetrically Apos ∪ {u, v}) is in strictly convex position.
  have hside_le : ∀ (Side : Finset (ℝ × ℝ)),
      Side ⊆ A →
      ((∀ x ∈ Side, 0 < orient2d u v x) ∨ (∀ x ∈ Side, orient2d u v x < 0)) →
      Side.card ≤ k - 3 := by
    intro Side hSideSub hSideSign
    let S : Finset (ℝ × ℝ) := insert u (insert v Side)
    have hu_notS : u ∉ Side := fun h => hu_notA (hSideSub h)
    have hv_notS : v ∉ Side := fun h => hv_notA (hSideSub h)
    have hScard : S.card = Side.card + 2 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [huv, hu_notS]),
          Finset.card_insert_of_notMem hv_notS]
    have hSsub : S ⊆ P := by
      intro x hx
      simp only [S, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxS
      · exact huP
      · exact hvP
      · exact hAsub (hSideSub hxS)
    have hSconv : InConvexPosition S := by
      classical
      intro x hx hmem
      simp only [S, Finset.mem_insert] at hx
      rcases hx with hxu | hxv | hxS
      · -- x = u: orient2d u v is 0 on {u, v} and strictly signed on Side
        rw [hxu] at hmem
        rcases mem_convexHull_finset_iff.mp hmem with ⟨w, hw0, hw1, hsum⟩
        have hzero : orient2d u v (∑ y ∈ S.erase u, w y • y) = 0 := by
          rw [hsum]; exact orient2d_self_left u v
        rw [orient2d_affine u v (S.erase u) w (fun y => y) hw1] at hzero
        have hwSide : ∀ y ∈ Side, w y = 0 := by
          intro y hy
          have hyE : y ∈ S.erase u := Finset.mem_erase.mpr ⟨fun h => hu_notS (h ▸ hy), by simp [S, hy]⟩
          rcases hSideSign with hpos | hneg
          · have hnn : ∀ z ∈ S.erase u, 0 ≤ w z * orient2d u v z := by
              intro z hz
              have hzS := Finset.mem_of_mem_erase hz
              simp only [S, Finset.mem_insert] at hzS
              rcases hzS with hzu | hzv | hzSide
              · exact absurd hzu (Finset.ne_of_mem_erase hz)
              · rw [hzv]; simp [orient2d_self_right]
              · exact mul_nonneg (hw0 z hz) (le_of_lt (hpos z hzSide))
            have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero y hyE
            exact (mul_eq_zero.mp ht).resolve_right (ne_of_gt (hpos y hy))
          · have hnn : ∀ z ∈ S.erase u, 0 ≤ w z * (-orient2d u v z) := by
              intro z hz
              have hzS := Finset.mem_of_mem_erase hz
              simp only [S, Finset.mem_insert] at hzS
              rcases hzS with hzu | hzv | hzSide
              · exact absurd hzu (Finset.ne_of_mem_erase hz)
              · rw [hzv]; simp [orient2d_self_right]
              · exact mul_nonneg (hw0 z hz) (by linarith [hneg z hzSide])
            have hneg_sum : ∑ z ∈ S.erase u, w z * (-orient2d u v z) = 0 := by
              simp only [mul_neg, Finset.sum_neg_distrib, hzero, neg_zero]
            have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg_sum y hyE
            exact (mul_eq_zero.mp ht).resolve_right (by linarith [hneg y hy])
        have hvE : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, by simp [S]⟩
        have hwv1 : w v = 1 := by
          rw [← hw1, Finset.sum_eq_single v]
          · intro z hz hzv
            have hzS := Finset.mem_of_mem_erase hz
            simp only [S, Finset.mem_insert] at hzS
            rcases hzS with hzu | hzv' | hzSide
            · exact absurd hzu (Finset.ne_of_mem_erase hz)
            · exact absurd hzv' hzv
            · exact hwSide z hzSide
          · intro hnm; exact absurd hvE hnm
        have huv_eq : v = u := by
          rw [← hsum, Finset.sum_eq_single v]
          · simp [hwv1]
          · intro z hz hzv
            have hzS := Finset.mem_of_mem_erase hz
            simp only [S, Finset.mem_insert] at hzS
            rcases hzS with hzu | hzv' | hzSide
            · exact absurd hzu (Finset.ne_of_mem_erase hz)
            · exact absurd hzv' hzv
            · simp [hwSide z hzSide]
          · intro hnm; exact absurd hvE hnm
        exact huv huv_eq.symm
      · -- x = v: symmetric to x = u
        rw [hxv] at hmem
        rcases mem_convexHull_finset_iff.mp hmem with ⟨w, hw0, hw1, hsum⟩
        have hzero : orient2d u v (∑ y ∈ S.erase v, w y • y) = 0 := by
          rw [hsum]; exact orient2d_self_right u v
        rw [orient2d_affine u v (S.erase v) w (fun y => y) hw1] at hzero
        have hwSide : ∀ y ∈ Side, w y = 0 := by
          intro y hy
          have hyE : y ∈ S.erase v := Finset.mem_erase.mpr ⟨fun h => hv_notS (h ▸ hy), by simp [S, hy]⟩
          rcases hSideSign with hpos | hneg
          · have hnn : ∀ z ∈ S.erase v, 0 ≤ w z * orient2d u v z := by
              intro z hz
              have hzS := Finset.mem_of_mem_erase hz
              simp only [S, Finset.mem_insert] at hzS
              rcases hzS with hzu | hzv | hzSide
              · rw [hzu]; simp [orient2d_self_left]
              · exact absurd hzv (Finset.ne_of_mem_erase hz)
              · exact mul_nonneg (hw0 z hz) (le_of_lt (hpos z hzSide))
            have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero y hyE
            exact (mul_eq_zero.mp ht).resolve_right (ne_of_gt (hpos y hy))
          · have hnn : ∀ z ∈ S.erase v, 0 ≤ w z * (-orient2d u v z) := by
              intro z hz
              have hzS := Finset.mem_of_mem_erase hz
              simp only [S, Finset.mem_insert] at hzS
              rcases hzS with hzu | hzv | hzSide
              · rw [hzu]; simp [orient2d_self_left]
              · exact absurd hzv (Finset.ne_of_mem_erase hz)
              · exact mul_nonneg (hw0 z hz) (by linarith [hneg z hzSide])
            have hneg_sum : ∑ z ∈ S.erase v, w z * (-orient2d u v z) = 0 := by
              simp only [mul_neg, Finset.sum_neg_distrib, hzero, neg_zero]
            have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg_sum y hyE
            exact (mul_eq_zero.mp ht).resolve_right (by linarith [hneg y hy])
        have huE : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, by simp [S]⟩
        have hwu1 : w u = 1 := by
          rw [← hw1, Finset.sum_eq_single u]
          · intro z hz hzu
            have hzS := Finset.mem_of_mem_erase hz
            simp only [S, Finset.mem_insert] at hzS
            rcases hzS with hzu' | hzv | hzSide
            · exact absurd hzu' hzu
            · exact absurd hzv (Finset.ne_of_mem_erase hz)
            · exact hwSide z hzSide
          · intro hnm; exact absurd huE hnm
        have huv_eq : u = v := by
          rw [← hsum, Finset.sum_eq_single u]
          · simp [hwu1]
          · intro z hz hzu
            have hzS := Finset.mem_of_mem_erase hz
            simp only [S, Finset.mem_insert] at hzS
            rcases hzS with hzu' | hzv | hzSide
            · exact absurd hzu' hzu
            · exact absurd hzv (Finset.ne_of_mem_erase hz)
            · simp [hwSide z hzSide]
          · intro hnm; exact absurd huE hnm
        exact huv huv_eq
      · -- x ∈ Side ⊆ A = outerLayer P: since S.erase x ⊆ P.erase x, immediate!
        have hxA : x ∈ A := hSideSub hxS
        have hsubE : ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
            ((P.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
          intro y hy
          simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
          exact ⟨hy.1, hSsub hy.2⟩
        have hx_not := (Finset.mem_filter.mp hxA).2
        exact hx_not (convexHull_mono hsubE hmem)
    by_contra hgt
    push Not at hgt
    have hk_le : k ≤ S.card := by omega
    rcases Finset.exists_subset_card_eq hk_le with ⟨K, hKS, hKcard⟩
    apply hnok K (hKS.trans hSsub) hKcard
    intro x hx hmem
    exact hSconv x (hKS hx) (convexHull_mono (by
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
      exact ⟨hy.1, hKS hy.2⟩) hmem)
  exact ⟨hpart, hpos_ne,
    hside_le Apos (Finset.filter_subset _ _) (Or.inl (fun x hx => (Finset.mem_filter.mp hx).2)),
    hneg_ne,
    hside_le Aneg (Finset.filter_subset _ _) (Or.inr (fun x hx => (Finset.mem_filter.mp hx).2))⟩

/-- **Theorem 1.2 (Part 2 — Far-Chain Arc-Containment Bound in `ℝ²`):**
Let `P ⊂ ℝ²` be in general position with no convex `k`-gon (`k ≥ 4`), `A = outerLayer P`,
and let `b : Fin m → ℝ × ℝ` (`m ≥ 3`) be an injective CCW strictly convex polygon inside
`P \ A` (meaning every edge `b(t) → b(t+1)` has all other vertices of `b` strictly on its
left: `0 < orient2d (b t) (b (t+1)) (b s)`). For any contiguous cyclic arc of `w` edges
(`1 ≤ w ≤ m - 2`), expressed after cyclic relabeling as the last `w` edges
`{c - 1, …, m - 1}` where `c = m + 1 - w` (`3 ≤ c ≤ m`), the subset of outer points whose
visible edges of `b` lie inside that arc (i.e. `∀ t < c - 1, 0 < orient2d (b t) (b (t+1)) x`)
has cardinality at most `k + w - m - 2`. -/
theorem thm1_2_far_chain_visibility {P : Finset (ℝ × ℝ)} {k m w : ℕ}
    (hk : 4 ≤ k) (hm : 3 ≤ m) (hw1 : 1 ≤ w) (hw2 : w ≤ m - 2)
    (hgp : NoThreeCollinear P) (hnok : NoConvexKGon P k)
    (b : Fin m → ℝ × ℝ)
    (hb_inj : Function.Injective b)
    (hb_in : ∀ t : Fin m, b t ∈ P \ outerLayer P)
    (hb_ccw : ∀ (t : Fin m) (hnext : t.val + 1 < m) (s : Fin m),
      s ≠ t → s ≠ ⟨t.val + 1, hnext⟩ →
      0 < orient2d (b t) (b ⟨t.val + 1, hnext⟩) (b s)) :
    let c := m + 1 - w
    let A := outerLayer P
    let AW := A.filter (fun x => ∀ t : Fin m, (h : t.val + 1 < c) →
      0 < orient2d (b t) (b ⟨t.val + 1, Nat.lt_of_lt_of_le h (Nat.sub_le_sub_left hw1 (m + 1))⟩) x)
    AW.card + c ≤ k - 1 := by
  let _ := hgp
  intro c A AW
  have hc3 : 3 ≤ c := by omega
  have hcm : c ≤ m := by omega
  let FW : Finset (ℝ × ℝ) := (Finset.univ.filter (fun t : Fin m => t.val < c)).image b
  have hFW_card : FW.card = c := by
    rw [Finset.card_image_of_injective _ hb_inj]
    have hfilt : (Finset.univ.filter (fun t : Fin m => t.val < c)).card = c := by
      have heq : (Finset.univ.filter (fun t : Fin m => t.val < c)) =
          (Finset.range c).attach.image (fun i => ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro ht; exact ⟨t.val, ht, Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro x y h; exact Subtype.ext (congrArg Fin.val h)
    exact hfilt
  have hdisj : Disjoint FW AW := by
    rw [Finset.disjoint_left]
    intro x hxF hxA
    rcases Finset.mem_image.mp hxF with ⟨t, _, rfl⟩
    exact (Finset.mem_sdiff.mp (hb_in t)).2 (Finset.mem_filter.mp hxA).1
  let S : Finset (ℝ × ℝ) := FW ∪ AW
  have hScard : S.card = AW.card + c := by
    rw [Finset.card_union_of_disjoint hdisj, hFW_card, add_comm]
  have hSsub : S ⊆ P := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxF | hxA
    · rcases Finset.mem_image.mp hxF with ⟨t, _, rfl⟩
      exact (Finset.mem_sdiff.mp (hb_in t)).1
    · exact outerLayer_subset P (Finset.mem_filter.mp hxA).1
  have hSconv : InConvexPosition S := by
    classical
    intro x hx hmem
    rcases Finset.mem_union.mp hx with hxF | hxA
    · -- x = b idx ∈ FW (idx.val < c): pick supporting edge (t, t+1) containing idx (t+1 < c).
      rcases Finset.mem_image.mp hxF with ⟨idx, hidx_m, rfl⟩
      have hidx_lt : idx.val < c := (Finset.mem_filter.mp hidx_m).2
      have hex_edge : ∃ (t : Fin m) (ht : t.val + 1 < c),
          idx = t ∨ idx = ⟨t.val + 1, by omega⟩ := by
        by_cases h1 : idx.val + 1 < c
        · exact ⟨idx, h1, Or.inl rfl⟩
        · have hpos : 1 ≤ idx.val := by omega
          exact ⟨⟨idx.val - 1, by omega⟩, by dsimp; omega, Or.inr (Fin.ext (by dsimp; omega))⟩
      rcases hex_edge with ⟨t, ht, hidx_eq⟩
      let t1 : Fin m := ⟨t.val + 1, by omega⟩
      have htt1 : t ≠ t1 := by intro h; have := congrArg Fin.val h; dsimp [t1] at this; omega
      have hbt_ne : b t ≠ b t1 := fun h => htt1 (hb_inj h)
      let other : Fin m := if idx = t then t1 else t
      have hidx_ne_other : idx ≠ other := by
        dsimp only [other]
        rcases hidx_eq with heq | heq
        · rw [heq]; simp [htt1]
        · have heq' : idx = t1 := heq
          rw [heq']; simp [htt1.symm]
      have hpos_rest : ∀ y ∈ S, y ≠ b t → y ≠ b t1 → 0 < orient2d (b t) (b t1) y := by
        intro y hy hy1 hy2
        rcases Finset.mem_union.mp hy with hyF | hyA
        · rcases Finset.mem_image.mp hyF with ⟨s, _, rfl⟩
          exact hb_ccw t (by omega) s (fun h => hy1 (congrArg b h)) (fun h => hy2 (congrArg b h))
        · exact (Finset.mem_filter.mp hyA).2 t ht
      have hzero : orient2d (b t) (b t1) (b idx) = 0 := by
        rcases hidx_eq with heq | heq
        · rw [heq]; exact orient2d_self_left _ _
        · rw [heq]; exact orient2d_self_right _ _
      rcases mem_convexHull_finset_iff.mp hmem with ⟨wt, hwt0, hwt1, hsum⟩
      have hzero' : ∑ y ∈ S.erase (b idx), wt y * orient2d (b t) (b t1) y = 0 := by
        rw [← orient2d_affine (b t) (b t1) (S.erase (b idx)) wt (fun y => y) hwt1, hsum]
        exact hzero
      have hnn : ∀ y ∈ S.erase (b idx), 0 ≤ wt y * orient2d (b t) (b t1) y := by
        intro y hy
        have hyS := Finset.mem_of_mem_erase hy
        by_cases hy1 : y = b t
        · subst hy1; simp [orient2d_self_left]
        · by_cases hy2 : y = b t1
          · subst hy2; simp [orient2d_self_right]
          · exact mul_nonneg (hwt0 y hy) (le_of_lt (hpos_rest y hyS hy1 hy2))
      have hwt_zero : ∀ y ∈ S.erase (b idx), y ≠ b other → wt y = 0 := by
        intro y hy hyo
        have hy1 : y ≠ b t := by
          intro h; subst h
          rcases hidx_eq with heq | heq
          · exact Finset.ne_of_mem_erase hy (congrArg b heq.symm)
          · have heq' : idx = t1 := heq
            apply hyo; dsimp only [other]; rw [heq']; simp [htt1.symm]
        have hy2 : y ≠ b t1 := by
          intro h; subst h
          rcases hidx_eq with heq | heq
          · apply hyo; dsimp only [other]; rw [heq]; simp
          · exact Finset.ne_of_mem_erase hy (congrArg b heq.symm)
        have hpos := hpos_rest y (Finset.mem_of_mem_erase hy) hy1 hy2
        have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero' y hy
        exact (mul_eq_zero.mp ht0).resolve_right (ne_of_gt hpos)
      have ho_in_S : b other ∈ S := by
        apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨other, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp only [other]; split_ifs <;> omega
      have ho_in_E : b other ∈ S.erase (b idx) :=
        Finset.mem_erase.mpr ⟨fun h => hidx_ne_other (hb_inj h).symm, ho_in_S⟩
      have hwto1 : wt (b other) = 1 := by
        rw [← hwt1, Finset.sum_eq_single (b other)]
        · intro y hy hyo; exact hwt_zero y hy hyo
        · intro hnm; exact absurd ho_in_E hnm
      have heq_b : b other = b idx := by
        rw [← hsum, Finset.sum_eq_single (b other)]
        · simp [hwto1]
        · intro y hy hyo; simp [hwt_zero y hy hyo]
        · intro hnm; exact absurd ho_in_E hnm
      exact hidx_ne_other (hb_inj heq_b).symm
    · -- x ∈ AW ⊆ outerLayer P: S.erase x ⊆ P.erase x
      have hx_out : x ∈ outerLayer P := (Finset.mem_filter.mp hxA).1
      have hsubE : ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
          ((P.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, hSsub hy.2⟩
      exact (Finset.mem_filter.mp hx_out).2 (convexHull_mono hsubE hmem)
  by_contra hgt
  push Not at hgt
  have hk_le : k ≤ S.card := by omega
  rcases Finset.exists_subset_card_eq hk_le with ⟨K, hKS, hKcard⟩
  apply hnok K (hKS.trans hSsub) hKcard
  intro x hx hmem
  exact hSconv x (hKS hx) (convexHull_mono (by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
    exact ⟨hy.1, hKS hy.2⟩) hmem)

end ErdosSzekeres33
