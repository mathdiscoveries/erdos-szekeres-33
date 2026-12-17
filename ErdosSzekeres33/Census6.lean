module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.AX5Equiv
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proposition 16 (1): the exact `n = 6` axiom census, machinery

Every alternating triple system on `Fin 6` is encoded by a 20-bit mask `m : Fin 1048576`
(`signMap6OfMask`), one bit per sorted triple. Each of `geo4`, `AX5` and the signotope
condition constrains at most five labels at a time, so it holds on `Fin 6` iff it holds on
each of the six 5-label restrictions `restrictAbove d χ` (`Fin.succAbove d`). The restriction
of mask `m` away from label `d` is the 10-bit mask `restrictMask d m`, a fixed bit
permutation of `m`. A predicate on `Fin 5` is tabulated once as a 1024-bit natural number
(`tblGeo4`, `tblAX5`, `tblSig`, checked against `checkGeo4`, `checkAX5Reduced`,
`checkSignotope5` by kernel evaluation), so `P (signMap6OfMask m)` becomes the Boolean
`ok6 T m`. The count over all `2^20` masks is the structural sum `cntHi6 T 10 0`, which the
four `Census6*` modules evaluate in 16 kernel-checked slices each.
-/

@[expose] public section

namespace ErdosSzekeres33

/-! ### 1. Encoding of alternating triple systems on `Fin 6` -/

/-- Index `0..19` of a sorted triple `a < b < c` in `Fin 6`. -/
def tripleIdx6 (a b c : Fin 6) : Nat :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 1, 4 => 2 | 0, 1, 5 => 3 | 0, 2, 3 => 4
  | 0, 2, 4 => 5 | 0, 2, 5 => 6 | 0, 3, 4 => 7 | 0, 3, 5 => 8 | 0, 4, 5 => 9
  | 1, 2, 3 => 10 | 1, 2, 4 => 11 | 1, 2, 5 => 12 | 1, 3, 4 => 13 | 1, 3, 5 => 14
  | 1, 4, 5 => 15 | 2, 3, 4 => 16 | 2, 3, 5 => 17 | 2, 4, 5 => 18
  | _, _, _ => 19

/-- Canonical bijection from `Fin 1048576` onto all `2^20 = 1,048,576` alternating triple
systems on `Fin 6`. -/
def signMap6OfMask (m : Fin 1048576) : SignMap 6 :=
  let v := m.val
  altOfOrdered (fun a b c =>
    match a.val, b.val, c.val with
    | 0, 1, 2 => v.testBit 0 | 0, 1, 3 => v.testBit 1 | 0, 1, 4 => v.testBit 2
    | 0, 1, 5 => v.testBit 3 | 0, 2, 3 => v.testBit 4 | 0, 2, 4 => v.testBit 5
    | 0, 2, 5 => v.testBit 6 | 0, 3, 4 => v.testBit 7 | 0, 3, 5 => v.testBit 8
    | 0, 4, 5 => v.testBit 9 | 1, 2, 3 => v.testBit 10 | 1, 2, 4 => v.testBit 11
    | 1, 2, 5 => v.testBit 12 | 1, 3, 4 => v.testBit 13 | 1, 3, 5 => v.testBit 14
    | 1, 4, 5 => v.testBit 15 | 2, 3, 4 => v.testBit 16 | 2, 3, 5 => v.testBit 17
    | 2, 4, 5 => v.testBit 18
    | _, _, _ => v.testBit 19)

/-- Count of `n = 6` alternating triple systems in `Fin 1048576` satisfying a predicate `P`. -/
noncomputable def countMasks6 (P : SignMap 6 → Prop) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (Fin 1048576)).filter (fun m => P (signMap6OfMask m))).card

theorem signMap6OfMask_eq (m : Fin 1048576) :
    signMap6OfMask m = altOfOrdered (fun a b c => m.val.testBit (tripleIdx6 a b c)) := by
  dsimp only [signMap6OfMask]
  congr 1
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

theorem signMap5OfMask_eq (m : Fin 1024) :
    signMap5OfMask m = altOfOrdered (fun a b c => m.val.testBit (tripleIdx5 a b c)) := by
  dsimp only [signMap5OfMask, signMap5OfBools]
  congr 1
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

theorem signMap6OfMask_isAlternating (m : Fin 1048576) : IsAlternating (signMap6OfMask m) :=
  altOfOrdered_isAlternating _

theorem signMap5OfMask_isAlternating (m : Fin 1024) : IsAlternating (signMap5OfMask m) :=
  altOfOrdered_isAlternating _

theorem signMap6OfMask_sorted (m : Fin 1048576) {a b c : Fin 6} (hab : a < b) (hbc : b < c) :
    signMap6OfMask m a b c = m.val.testBit (tripleIdx6 a b c) := by
  rw [signMap6OfMask_eq]
  simp [altOfOrdered, hab, hbc]

/-! ### 2. Agreement on pairwise-distinct triples -/

/-- Two sign maps agree on every pairwise-distinct triple. -/
def AgreeDistinct {n : ℕ} (χ ψ : SignMap n) : Prop :=
  ∀ a b c, PairwiseDistinct3 a b c → χ a b c = ψ a b c

theorem AgreeDistinct.symm {n : ℕ} {χ ψ : SignMap n} (h : AgreeDistinct χ ψ) :
    AgreeDistinct ψ χ :=
  fun a b c hd => (h a b c hd).symm

theorem altOfOrdered_congr {n : ℕ} {f g : Fin n → Fin n → Fin n → Bool}
    (h : ∀ a b c, a < b → b < c → f a b c = g a b c) :
    AgreeDistinct (altOfOrdered f) (altOfOrdered g) := by
  intro a b c ⟨hab, hac, hbc⟩
  unfold altOfOrdered
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  all_goals try exact absurd (lt_trans h1 h2) (lt_asymm h3)
  all_goals try exact absurd (lt_trans h2 h1) (lt_asymm h3)
  all_goals simp only [h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3, ↓reduceIte]
  all_goals first
    | exact h _ _ _ ‹_› ‹_›
    | exact congrArg (!·) (h _ _ _ ‹_› ‹_›)

theorem altOfOrdered_self {n : ℕ} {χ : SignMap n} (hχ : IsAlternating χ) :
    AgreeDistinct (altOfOrdered χ) χ := by
  intro a b c hd
  obtain ⟨hab, hac, hbc⟩ := id hd
  unfold altOfOrdered
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  all_goals try exact absurd (lt_trans h1 h2) (lt_asymm h3)
  all_goals try exact absurd (lt_trans h2 h1) (lt_asymm h3)
  all_goals simp only [h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3, ↓reduceIte]
  all_goals first
    | exact hχ.rot2 hd
    | exact hχ.1 a b c hd
    | rw [hχ.2 a b c hd, Bool.not_not]
    | rw [hχ.swap12 hd, Bool.not_not]
    | rw [hχ.swap13 hd, Bool.not_not]

theorem cyc4Pattern_congr {n : ℕ} {χ ψ : SignMap n} (h : AgreeDistinct χ ψ)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    cyc4Pattern χ a b c d = cyc4Pattern ψ a b c d := by
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  simp only [cyc4Pattern]
  rw [h a b c ⟨hab.ne, hac.ne, hbc.ne⟩, h b c d ⟨hbc.ne, hbd.ne, hcd.ne⟩,
    h c d a ⟨hcd.ne, hac.ne', had.ne'⟩, h d a b ⟨had.ne', hbd.ne', hab.ne⟩]

theorem geo4_iff_of_agree {n : ℕ} {χ ψ : SignMap n} (h : AgreeDistinct χ ψ) :
    SatisfiesGeo4 χ ↔ SatisfiesGeo4 ψ := by
  unfold SatisfiesGeo4
  constructor
  · intro H a b c d hab hbc hcd
    rw [← cyc4Pattern_congr h hab hbc hcd]
    exact H a b c d hab hbc hcd
  · intro H a b c d hab hbc hcd
    rw [cyc4Pattern_congr h hab hbc hcd]
    exact H a b c d hab hbc hcd

theorem ax5_of_agree {n : ℕ} {χ ψ : SignMap n} (h : AgreeDistinct χ ψ)
    (H : SatisfiesAX5Full χ) : SatisfiesAX5Full ψ := by
  unfold SatisfiesAX5Full at H ⊢
  intro p1 p2 p3 p4 p5 hd h123 h124 h125 h134 h145
  obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := id hd
  rw [← h p1 p2 p3 ⟨h12, h13, h23⟩] at h123
  rw [← h p1 p2 p4 ⟨h12, h14, h24⟩] at h124
  rw [← h p1 p2 p5 ⟨h12, h15, h25⟩] at h125
  rw [← h p1 p3 p4 ⟨h13, h14, h34⟩] at h134
  rw [← h p1 p4 p5 ⟨h14, h15, h45⟩] at h145
  rw [← h p1 p3 p5 ⟨h13, h15, h35⟩]
  exact H p1 p2 p3 p4 p5 hd h123 h124 h125 h134 h145

theorem ax5_iff_of_agree {n : ℕ} {χ ψ : SignMap n} (h : AgreeDistinct χ ψ) :
    SatisfiesAX5Full χ ↔ SatisfiesAX5Full ψ :=
  ⟨ax5_of_agree h, ax5_of_agree h.symm⟩

/-- The ordered-quadruple half of `IsRank3Signotope`. -/
def SignotopeQuads {n : ℕ} (χ : SignMap n) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    isSignotopeQuad (χ a b c) (χ a b d) (χ a c d) (χ b c d) = true

theorem isRank3Signotope_iff {n : ℕ} (χ : SignMap n) :
    IsRank3Signotope χ ↔ IsAlternating χ ∧ SignotopeQuads χ :=
  Iff.rfl

theorem quads_of_agree {n : ℕ} {χ ψ : SignMap n} (h : AgreeDistinct χ ψ)
    (H : SignotopeQuads χ) : SignotopeQuads ψ := by
  unfold SignotopeQuads at H ⊢
  intro a b c d hab hbc hcd
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  rw [← h a b c ⟨hab.ne, hac.ne, hbc.ne⟩, ← h a b d ⟨hab.ne, had.ne, hbd.ne⟩,
    ← h a c d ⟨hac.ne, had.ne, hcd.ne⟩, ← h b c d ⟨hbc.ne, hbd.ne, hcd.ne⟩]
  exact H a b c d hab hbc hcd

theorem quads_iff_of_agree {n : ℕ} {χ ψ : SignMap n} (h : AgreeDistinct χ ψ) :
    SignotopeQuads χ ↔ SignotopeQuads ψ :=
  ⟨quads_of_agree h, quads_of_agree h.symm⟩

/-! ### 3. Five-label restrictions -/

/-- Restriction of a sign map on `Fin (n + 1)` to the labels other than `d`. -/
def restrictAbove {n : ℕ} (d : Fin (n + 1)) (χ : SignMap (n + 1)) : SignMap n :=
  fun a b c => χ (d.succAbove a) (d.succAbove b) (d.succAbove c)

theorem exists_missing4 : ∀ a b c e : Fin 6, ∃ d : Fin 6, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ e := by
  decide +kernel

theorem exists_missing5 :
    ∀ a b c e f : Fin 6, ∃ d : Fin 6, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ e ∧ d ≠ f := by
  decide +kernel

theorem forall_lt4_iff (Φ : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Prop) :
    (∀ a b c e : Fin 6, a < b → b < c → c < e → Φ a b c e) ↔
      ∀ d : Fin 6, ∀ a b c e : Fin 5, a < b → b < c → c < e →
        Φ (d.succAbove a) (d.succAbove b) (d.succAbove c) (d.succAbove e) := by
  constructor
  · intro H d a b c e hab hbc hce
    have hs := Fin.strictMono_succAbove d
    exact H _ _ _ _ (hs.lt_iff_lt.mpr hab) (hs.lt_iff_lt.mpr hbc) (hs.lt_iff_lt.mpr hce)
  · intro H a b c e hab hbc hce
    obtain ⟨d, hda, hdb, hdc, hde⟩ := exists_missing4 a b c e
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hda.symm
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hdb.symm
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hdc.symm
    obtain ⟨e', rfl⟩ := Fin.exists_succAbove_eq hde.symm
    have hs := Fin.strictMono_succAbove d
    exact H d a' b' c' e' (hs.lt_iff_lt.mp hab) (hs.lt_iff_lt.mp hbc) (hs.lt_iff_lt.mp hce)

theorem forall_pd5_iff (Φ : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Prop) :
    (∀ p1 p2 p3 p4 p5 : Fin 6, PairwiseDistinct5 p1 p2 p3 p4 p5 → Φ p1 p2 p3 p4 p5) ↔
      ∀ d : Fin 6, ∀ q1 q2 q3 q4 q5 : Fin 5, PairwiseDistinct5 q1 q2 q3 q4 q5 →
        Φ (d.succAbove q1) (d.succAbove q2) (d.succAbove q3) (d.succAbove q4)
          (d.succAbove q5) := by
  constructor
  · intro H d q1 q2 q3 q4 q5 hd
    obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hd
    have hi := (Fin.strictMono_succAbove d).injective
    exact H _ _ _ _ _ ⟨hi.ne h12, hi.ne h13, hi.ne h14, hi.ne h15, hi.ne h23, hi.ne h24,
      hi.ne h25, hi.ne h34, hi.ne h35, hi.ne h45⟩
  · intro H p1 p2 p3 p4 p5 hd
    obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ := exists_missing5 p1 p2 p3 p4 p5
    obtain ⟨q1, rfl⟩ := Fin.exists_succAbove_eq hd1.symm
    obtain ⟨q2, rfl⟩ := Fin.exists_succAbove_eq hd2.symm
    obtain ⟨q3, rfl⟩ := Fin.exists_succAbove_eq hd3.symm
    obtain ⟨q4, rfl⟩ := Fin.exists_succAbove_eq hd4.symm
    obtain ⟨q5, rfl⟩ := Fin.exists_succAbove_eq hd5.symm
    obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hd
    exact H d q1 q2 q3 q4 q5 ⟨ne_of_apply_ne _ h12, ne_of_apply_ne _ h13,
      ne_of_apply_ne _ h14, ne_of_apply_ne _ h15, ne_of_apply_ne _ h23, ne_of_apply_ne _ h24,
      ne_of_apply_ne _ h25, ne_of_apply_ne _ h34, ne_of_apply_ne _ h35, ne_of_apply_ne _ h45⟩

theorem geo4_iff_restrict (χ : SignMap 6) :
    SatisfiesGeo4 χ ↔ ∀ d : Fin 6, SatisfiesGeo4 (restrictAbove d χ) :=
  forall_lt4_iff (fun a b c e => isForbiddenCyc4 (cyc4Pattern χ a b c e) = false)

theorem ax5_iff_restrict (χ : SignMap 6) :
    SatisfiesAX5Full χ ↔ ∀ d : Fin 6, SatisfiesAX5Full (restrictAbove d χ) :=
  forall_pd5_iff (fun p1 p2 p3 p4 p5 => χ p1 p2 p3 = true → χ p1 p2 p4 = true →
    χ p1 p2 p5 = true → χ p1 p3 p4 = true → χ p1 p4 p5 = true → χ p1 p3 p5 = true)

theorem quads_iff_restrict (χ : SignMap 6) :
    SignotopeQuads χ ↔ ∀ d : Fin 6, SignotopeQuads (restrictAbove d χ) :=
  forall_lt4_iff (fun a b c e =>
    isSignotopeQuad (χ a b c) (χ a b e) (χ a c e) (χ b c e) = true)

/-! ### 4. Restriction as a bit permutation of the mask -/

/-- Sorted-triple positions in `Fin 6` of the ten sorted triples of `Fin 5` under
`Fin.succAbove d`, indexed by `d`. -/
def posLists6 : List (List Nat) :=
  [[10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [4, 5, 6, 7, 8, 9, 16, 17, 18, 19],
   [1, 2, 3, 7, 8, 9, 13, 14, 15, 19], [0, 2, 3, 5, 6, 9, 11, 12, 15, 18],
   [0, 1, 3, 4, 6, 8, 10, 12, 14, 17], [0, 1, 2, 4, 5, 7, 10, 11, 13, 16]]

def posTbl6 (d : Fin 6) (k : Nat) : Nat := (posLists6.getD d.val []).getD k 0

theorem idx_succAbove : ∀ d : Fin 6, ∀ a b c : Fin 5, a < b → b < c →
    tripleIdx6 (d.succAbove a) (d.succAbove b) (d.succAbove c) =
      posTbl6 d (tripleIdx5 a b c) := by
  decide +kernel

theorem tripleIdx5_lt : ∀ a b c : Fin 5, a < b → b < c → tripleIdx5 a b c < 10 := by
  decide +kernel

/-- The `w`-bit block of `m` starting at bit `s`, moved to start at bit `t`. -/
def bitBlock (m s w t : Nat) : Nat := ((m >>> s) % 2 ^ w) <<< t

theorem testBit_bitBlock (m s w t i : Nat) :
    (bitBlock m s w t).testBit i =
      (decide (i ≥ t) && (decide (i - t < w) && m.testBit (s + (i - t)))) := by
  simp only [bitBlock, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem bitBlock_lt (m s w t : Nat) (h : t + w ≤ 10) : bitBlock m s w t < 2 ^ 10 := by
  unfold bitBlock
  rw [Nat.shiftLeft_eq]
  calc (m >>> s) % 2 ^ w * 2 ^ t < 2 ^ w * 2 ^ t :=
        mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.two_pow_pos t)
    _ = 2 ^ (w + t) := (pow_add 2 w t).symm
    _ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The 10-bit mask of `restrictAbove 0`. -/
def rMask0 (m : Nat) : Nat := m >>> 10

/-- The 10-bit mask of `restrictAbove 1`. -/
def rMask1 (m : Nat) : Nat := bitBlock m 4 6 0 ||| bitBlock m 16 4 6

/-- The 10-bit mask of `restrictAbove 2`. -/
def rMask2 (m : Nat) : Nat :=
  bitBlock m 1 3 0 ||| bitBlock m 7 3 3 ||| bitBlock m 13 3 6 ||| bitBlock m 19 1 9

/-- The 10-bit mask of `restrictAbove 3`. -/
def rMask3 (m : Nat) : Nat :=
  bitBlock m 0 1 0 ||| bitBlock m 2 2 1 ||| bitBlock m 5 2 3 ||| bitBlock m 9 1 5 |||
    bitBlock m 11 2 6 ||| bitBlock m 15 1 8 ||| bitBlock m 18 1 9

/-- The 10-bit mask of `restrictAbove 4`. -/
def rMask4 (m : Nat) : Nat :=
  bitBlock m 0 2 0 ||| bitBlock m 3 2 2 ||| bitBlock m 6 1 4 ||| bitBlock m 8 1 5 |||
    bitBlock m 10 1 6 ||| bitBlock m 12 1 7 ||| bitBlock m 14 1 8 ||| bitBlock m 17 1 9

/-- The 10-bit mask of `restrictAbove 5`. -/
def rMask5 (m : Nat) : Nat :=
  bitBlock m 0 3 0 ||| bitBlock m 4 2 3 ||| bitBlock m 7 1 5 ||| bitBlock m 10 2 6 |||
    bitBlock m 13 1 8 ||| bitBlock m 16 1 9

/-- The 10-bit mask of the restriction away from label `d`. -/
def restrictMask (d : Fin 6) (m : Nat) : Nat :=
  match d.val with
  | 0 => rMask0 m | 1 => rMask1 m | 2 => rMask2 m | 3 => rMask3 m | 4 => rMask4 m
  | _ => rMask5 m

theorem rMask0_testBit (m k : Nat) (hk : k < 10) :
    (rMask0 m).testBit k = m.testBit (posTbl6 0 k) := by
  interval_cases k <;> simp [rMask0, Nat.testBit_shiftRight] <;> rfl

theorem rMask1_testBit (m k : Nat) (hk : k < 10) :
    (rMask1 m).testBit k = m.testBit (posTbl6 1 k) := by
  interval_cases k <;> simp [rMask1, Nat.testBit_or, testBit_bitBlock, -Nat.testBit_zero] <;> rfl

theorem rMask2_testBit (m k : Nat) (hk : k < 10) :
    (rMask2 m).testBit k = m.testBit (posTbl6 2 k) := by
  interval_cases k <;> simp [rMask2, Nat.testBit_or, testBit_bitBlock, -Nat.testBit_zero] <;> rfl

theorem rMask3_testBit (m k : Nat) (hk : k < 10) :
    (rMask3 m).testBit k = m.testBit (posTbl6 3 k) := by
  interval_cases k <;> simp [rMask3, Nat.testBit_or, testBit_bitBlock, -Nat.testBit_zero] <;> rfl

theorem rMask4_testBit (m k : Nat) (hk : k < 10) :
    (rMask4 m).testBit k = m.testBit (posTbl6 4 k) := by
  interval_cases k <;> simp [rMask4, Nat.testBit_or, testBit_bitBlock, -Nat.testBit_zero] <;> rfl

theorem rMask5_testBit (m k : Nat) (hk : k < 10) :
    (rMask5 m).testBit k = m.testBit (posTbl6 5 k) := by
  interval_cases k <;> simp [rMask5, Nat.testBit_or, testBit_bitBlock, -Nat.testBit_zero] <;> rfl

theorem restrictMask_testBit (d : Fin 6) (m k : Nat) (hk : k < 10) :
    (restrictMask d m).testBit k = m.testBit (posTbl6 d k) := by
  fin_cases d
  exacts [rMask0_testBit m k hk, rMask1_testBit m k hk, rMask2_testBit m k hk,
    rMask3_testBit m k hk, rMask4_testBit m k hk, rMask5_testBit m k hk]

theorem rMask0_lt (m : Nat) (hm : m < 1048576) : rMask0 m < 2 ^ 10 := by
  have h10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  rw [rMask0, Nat.shiftRight_eq_div_pow, h10]
  omega

theorem rMask1_lt (m : Nat) : rMask1 m < 2 ^ 10 := by
  unfold rMask1
  repeat' apply Nat.or_lt_two_pow
  all_goals exact bitBlock_lt _ _ _ _ (by norm_num)

theorem rMask2_lt (m : Nat) : rMask2 m < 2 ^ 10 := by
  unfold rMask2
  repeat' apply Nat.or_lt_two_pow
  all_goals exact bitBlock_lt _ _ _ _ (by norm_num)

theorem rMask3_lt (m : Nat) : rMask3 m < 2 ^ 10 := by
  unfold rMask3
  repeat' apply Nat.or_lt_two_pow
  all_goals exact bitBlock_lt _ _ _ _ (by norm_num)

theorem rMask4_lt (m : Nat) : rMask4 m < 2 ^ 10 := by
  unfold rMask4
  repeat' apply Nat.or_lt_two_pow
  all_goals exact bitBlock_lt _ _ _ _ (by norm_num)

theorem rMask5_lt (m : Nat) : rMask5 m < 2 ^ 10 := by
  unfold rMask5
  repeat' apply Nat.or_lt_two_pow
  all_goals exact bitBlock_lt _ _ _ _ (by norm_num)

theorem restrictMask_lt (d : Fin 6) (m : Nat) (hm : m < 1048576) : restrictMask d m < 1024 := by
  have h10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  rw [← h10]
  fin_cases d
  exacts [rMask0_lt m hm, rMask1_lt m, rMask2_lt m, rMask3_lt m, rMask4_lt m, rMask5_lt m]

/-- The 10-bit mask of the restriction of `signMap6OfMask m` away from label `d`. -/
def restrictFin (d : Fin 6) (m : Fin 1048576) : Fin 1024 :=
  ⟨restrictMask d m.val, restrictMask_lt d m.val m.isLt⟩

theorem restrict_agree (d : Fin 6) (m : Fin 1048576) :
    AgreeDistinct (restrictAbove d (signMap6OfMask m)) (signMap5OfMask (restrictFin d m)) := by
  have hcomp : restrictAbove d (signMap6OfMask m) =
      altOfOrdered (fun a b c => m.val.testBit
        (tripleIdx6 (d.succAbove a) (d.succAbove b) (d.succAbove c))) := by
    funext a b c
    simp only [restrictAbove, signMap6OfMask_eq, altOfOrdered,
      (Fin.strictMono_succAbove d).lt_iff_lt]
  rw [hcomp, signMap5OfMask_eq]
  apply altOfOrdered_congr
  intro a b c hab hbc
  show m.val.testBit _ = (restrictMask d m.val).testBit (tripleIdx5 a b c)
  rw [restrictMask_testBit d m.val _ (tripleIdx5_lt a b c hab hbc), ← idx_succAbove d a b c hab hbc]

/-! ### 5. Tabulated `n = 5` predicates -/

/-- Bit `r` is `checkGeo4 5 (signMap5OfMask r)`. -/
def tblGeo4 : Nat := 179581924537108134463711208552062363784269500830962122152534366297617869837016874472905952318662860397338682176405138711300600677165850819315277070761157731562918558774095833698254981276873927115521072006883300348933584969694195621696911425627480544669301995165258632175017778579309891164617768347369722994175

/-- Bit `r` is `checkAX5Reduced 5 (signMap5OfMask r)`. -/
def tblAX5 : Nat := 153833769258880849724576840283403575450880882105171251994481159973228557576859075662437911025914230873969348189189105407052196504304022064797445013163128912617033477999456368177265473023132996886533071599591675875995597254526935892310932354004050253943297570661314959633443544994944542379384291956523170564315

/-- Bitwise conjunction of `tblGeo4` and `tblAX5`. -/
def tblCC : Nat := 153833769258829755433027630543939951543386379584139469979358102713330520433951306858845196228712026359679833570615002678575909513720370642234164370317046838513287820977944456940584919047308408728100803223215742506367074871129115612577945925445143834297943380225027354618823816315940348703016167947323608959195

/-- Bit `r` is `checkSignotope5 (signMap5OfMask r)`. -/
def tblSig : Nat := 146811423184809310991128340493092230265885334650374831441371141417216461979411787431633738333959805451858189635097570005317646344855399858514036746196415981424090687691346479155483943775933404899381205082925995996766760980812493103570746036146434156695531022732401497305918984263032053571301866680858148112523

theorem tblGeo4_spec : (List.finRange 1024).all
    (fun r => checkGeo4 5 (signMap5OfMask r) == tblGeo4.testBit r.val) = true := by
  decide +kernel

theorem tblAX5_spec : (List.finRange 1024).all
    (fun r => checkAX5Reduced 5 (signMap5OfMask r) == tblAX5.testBit r.val) = true := by
  decide +kernel

theorem tblSig_spec : (List.finRange 1024).all
    (fun r => checkSignotope5 (signMap5OfMask r) == tblSig.testBit r.val) = true := by
  decide +kernel

theorem tblCC_eq : tblCC = tblGeo4 &&& tblAX5 := by
  decide +kernel

theorem tblGeo4_testBit (r : Fin 1024) :
    tblGeo4.testBit r.val = checkGeo4 5 (signMap5OfMask r) := by
  have h := tblGeo4_spec
  rw [List.all_eq_true] at h
  exact (beq_iff_eq.mp (h r (List.mem_finRange r))).symm

theorem tblAX5_testBit (r : Fin 1024) :
    tblAX5.testBit r.val = checkAX5Reduced 5 (signMap5OfMask r) := by
  have h := tblAX5_spec
  rw [List.all_eq_true] at h
  exact (beq_iff_eq.mp (h r (List.mem_finRange r))).symm

theorem tblSig_testBit (r : Fin 1024) :
    tblSig.testBit r.val = checkSignotope5 (signMap5OfMask r) := by
  have h := tblSig_spec
  rw [List.all_eq_true] at h
  exact (beq_iff_eq.mp (h r (List.mem_finRange r))).symm

theorem checkGeo4_eq_true_iff {n : ℕ} (χ : SignMap n) :
    checkGeo4 n χ = true ↔ SatisfiesGeo4 χ := by
  simp only [checkGeo4, List.all_eq_true, List.mem_finRange, mem_drop_finRange_iff,
    Bool.not_eq_true', true_implies]
  constructor
  · intro h a b c d hab hbc hcd; exact h a b hab c hbc d hcd
  · intro h a b hab c hbc d hcd; exact h a b c d hab hbc hcd

theorem checkSignotope5_eq_true_iff (χ : SignMap 5) :
    checkSignotope5 χ = true ↔ SignotopeQuads χ := by
  simp only [checkSignotope5, List.all_eq_true, List.mem_finRange, mem_drop_finRange_iff,
    true_implies, SignotopeQuads]
  constructor
  · intro h a b c d hab hbc hcd; exact h a b hab c hbc d hcd
  · intro h a b hab c hbc d hcd; exact h a b c d hab hbc hcd

theorem checkAX5Reduced_eq_true_iff {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ) :
    checkAX5Reduced n χ = true ↔ SatisfiesAX5Full χ := by
  have heq : SatisfiesAX5Reduced χ ↔ SatisfiesAX5Full χ :=
    thm2_1_reduced_ax5_equiv_full χ hχ
  rw [← heq]
  simp only [checkAX5Reduced, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h p1 p2 p3 p4 p5 hd h34 h35 hp1 hp2 hp3 hp4 hp5
    rcases hd with ⟨h12, h13, h14, h15, h23, h24, h25, _, _, h45⟩
    have hc := h p1 p2
    simp only [beq_iff_eq, h12, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hc
    have hc := hc p3
    simp only [Bool.or_eq_true, beq_iff_eq, h13.symm, h23.symm, or_self, ↓reduceIte,
      List.all_eq_true, mem_drop_finRange_iff] at hc
    have hc := hc p4 h34
    simp only [h14.symm, h24.symm, or_self, ↓reduceIte,
      List.all_eq_true, mem_drop_finRange_iff] at hc
    have hc := hc p5 h35
    simp only [h15.symm, h25.symm, h45.symm, or_self, ↓reduceIte,
      hp1, hp2, hp3, hp4, hp5, Bool.and_self, Bool.not_true, Bool.false_or] at hc
    exact hc
  · intro h p1 p2
    split_ifs with h12
    · rfl
    · rw [List.all_eq_true]; intro p3 _
      split_ifs with h3
      · rfl
      · rw [List.all_eq_true]; intro p4 hp4
        have h34 : p3 < p4 := mem_drop_finRange_iff (a := p3) (b := p4) |>.mp hp4
        split_ifs with h4
        · rfl
        · rw [List.all_eq_true]; intro p5 hp5
          have h35 : p3 < p5 := mem_drop_finRange_iff (a := p3) (b := p5) |>.mp hp5
          split_ifs with h5
          · rfl
          · have h12' : p1 ≠ p2 := by simpa using h12
            have h3' : p3 ≠ p1 ∧ p3 ≠ p2 := by
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3; exact h3
            have h4' : p4 ≠ p1 ∧ p4 ≠ p2 := by
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h4; exact h4
            have h5' : p5 ≠ p1 ∧ p5 ≠ p2 ∧ p5 ≠ p4 := by
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h5
              exact ⟨h5.1.1, h5.1.2, h5.2⟩
            have hpd : PairwiseDistinct5 p1 p2 p3 p4 p5 :=
              ⟨h12', h3'.1.symm, h4'.1.symm, h5'.1.symm, h3'.2.symm, h4'.2.symm, h5'.2.1.symm,
               h34.ne, h35.ne, h5'.2.2.symm⟩
            by_cases hprem :
                (χ p1 p2 p3 && χ p1 p2 p4 && χ p1 p2 p5 && χ p1 p3 p4 && χ p1 p4 p5) = true
            · simp only [Bool.and_eq_true] at hprem
              have hres := h p1 p2 p3 p4 p5 hpd h34 h35
                hprem.1.1.1.1 hprem.1.1.1.2 hprem.1.1.2 hprem.1.2 hprem.2
              simp [hres]
            · simp [Bool.eq_false_iff.mpr hprem]

/-! ### 6. The per-mask Boolean test -/

/-- Table `T` accepts the five restrictions away from labels `1..5`. -/
def okLo6 (T m : Nat) : Bool :=
  T.testBit (rMask1 m) && T.testBit (rMask2 m) && T.testBit (rMask3 m) &&
    T.testBit (rMask4 m) && T.testBit (rMask5 m)

/-- Table `T` accepts all six 5-label restrictions of mask `m`. -/
def ok6 (T m : Nat) : Bool := T.testBit (rMask0 m) && okLo6 T m

theorem ok6_iff (T m : Nat) :
    ok6 T m = true ↔ ∀ d : Fin 6, T.testBit (restrictMask d m) = true := by
  simp only [ok6, okLo6, Bool.and_eq_true]
  constructor
  · rintro ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ d
    fin_cases d
    exacts [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨h 0, ⟨⟨⟨h 1, h 2⟩, h 3⟩, h 4⟩, h 5⟩

theorem ok6_land (T U m : Nat) : ok6 (T &&& U) m = true ↔ ok6 T m = true ∧ ok6 U m = true := by
  rw [ok6_iff, ok6_iff, ok6_iff]
  simp only [Nat.testBit_and, Bool.and_eq_true, forall_and]

theorem geo4_iff_ok6 (m : Fin 1048576) :
    SatisfiesGeo4 (signMap6OfMask m) ↔ ok6 tblGeo4 m.val = true := by
  rw [geo4_iff_restrict, ok6_iff]
  refine forall_congr' fun d => ?_
  rw [show restrictMask d m.val = (restrictFin d m).val from rfl, tblGeo4_testBit,
    checkGeo4_eq_true_iff]
  exact geo4_iff_of_agree (restrict_agree d m)

theorem ax5_iff_ok6 (m : Fin 1048576) :
    SatisfiesAX5Full (signMap6OfMask m) ↔ ok6 tblAX5 m.val = true := by
  rw [ax5_iff_restrict, ok6_iff]
  refine forall_congr' fun d => ?_
  rw [show restrictMask d m.val = (restrictFin d m).val from rfl, tblAX5_testBit,
    checkAX5Reduced_eq_true_iff _ (signMap5OfMask_isAlternating _)]
  exact ax5_iff_of_agree (restrict_agree d m)

theorem cc_iff_ok6 (m : Fin 1048576) :
    IsCCSystem (signMap6OfMask m) ↔ ok6 tblCC m.val = true := by
  rw [tblCC_eq, ok6_land, ← geo4_iff_ok6, ← ax5_iff_ok6]
  unfold IsCCSystem
  simp only [signMap6OfMask_isAlternating m, true_and]

theorem sig_iff_ok6 (m : Fin 1048576) :
    IsRank3Signotope (signMap6OfMask m) ↔ ok6 tblSig m.val = true := by
  rw [isRank3Signotope_iff, quads_iff_restrict, ok6_iff]
  simp only [signMap6OfMask_isAlternating m, true_and]
  refine forall_congr' fun d => ?_
  rw [show restrictMask d m.val = (restrictFin d m).val from rfl, tblSig_testBit,
    checkSignotope5_eq_true_iff]
  exact quads_iff_of_agree (restrict_agree d m)

/-! ### 7. Structural counting -/

/-- Number of `i < 2^k` with `okLo6 T (m + i)`. -/
def cntLo6 (T : Nat) : Nat → Nat → Nat
  | 0, m => (okLo6 T m).toNat
  | k + 1, m => cntLo6 T k m + cntLo6 T k (m + 2 ^ k)

/-- Number of masks `m` with high part in `[h, h + 2^k)` and `ok6 T m`; a high part `h`
rejected by `T` contributes `0` without scanning its 1024 low parts. -/
def cntHi6 (T : Nat) : Nat → Nat → Nat
  | 0, h => if T.testBit h then cntLo6 T 10 (h * 1024) else 0
  | k + 1, h => cntHi6 T k h + cntHi6 T k (h + 2 ^ k)

theorem cntLo6_eq (T : Nat) :
    ∀ k m, cntLo6 T k m = ∑ i ∈ Finset.range (2 ^ k), (okLo6 T (m + i)).toNat
  | 0, m => by simp [cntLo6]
  | k + 1, m => by
    show cntLo6 T k m + cntLo6 T k (m + 2 ^ k) = _
    rw [cntLo6_eq T k m, cntLo6_eq T k (m + 2 ^ k), pow_succ, mul_two, Finset.sum_range_add]
    simp only [add_assoc]

theorem rMask0_hi (h x : Nat) (hx : x < 1024) : rMask0 (h * 1024 + x) = h := by
  rw [rMask0, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 10 = 1024 by norm_num]
  omega

theorem cntHi6_eq (T : Nat) :
    ∀ k h, cntHi6 T k h = ∑ i ∈ Finset.range (2 ^ k * 1024), (ok6 T (h * 1024 + i)).toNat
  | 0, h => by
    show (if T.testBit h then cntLo6 T 10 (h * 1024) else 0) = _
    rw [pow_zero, one_mul]
    have hr : ∀ i ∈ Finset.range 1024, (ok6 T (h * 1024 + i)).toNat =
        (T.testBit h && okLo6 T (h * 1024 + i)).toNat := by
      intro i hi
      rw [ok6, rMask0_hi h i (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl hr, cntLo6_eq]
    cases T.testBit h <;> simp
  | k + 1, h => by
    show cntHi6 T k h + cntHi6 T k (h + 2 ^ k) = _
    rw [cntHi6_eq T k h, cntHi6_eq T k (h + 2 ^ k),
      show 2 ^ (k + 1) * 1024 = 2 ^ k * 1024 + 2 ^ k * 1024 by ring, Finset.sum_range_add]
    have e : ∀ i ∈ Finset.range (2 ^ k * 1024), (ok6 T ((h + 2 ^ k) * 1024 + i)).toNat =
        (ok6 T (h * 1024 + (2 ^ k * 1024 + i))).toNat := by
      intro i _
      rw [show (h + 2 ^ k) * 1024 + i = h * 1024 + (2 ^ k * 1024 + i) by ring]
    rw [Finset.sum_congr rfl e]

theorem countMasks6_eq (P : SignMap 6 → Prop) (T : Nat)
    (hP : ∀ m : Fin 1048576, P (signMap6OfMask m) ↔ ok6 T m.val = true) :
    countMasks6 P = cntHi6 T 10 0 := by
  classical
  have hs : ∑ i : Fin 1048576, (ok6 T i.val).toNat =
      ∑ i ∈ Finset.range 1048576, (ok6 T i).toNat :=
    Fin.sum_univ_eq_sum_range (fun x => (ok6 T x).toNat) 1048576
  rw [cntHi6_eq T 10 0, show (2 : ℕ) ^ 10 * 1024 = 1048576 by norm_num]
  simp only [zero_mul, zero_add]
  rw [← hs]
  unfold countMasks6
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : P (signMap6OfMask m)
  · simp [h, (hP m).mp h]
  · have hf : ok6 T m.val = false := by
      cases hb : ok6 T m.val
      · rfl
      · exact absurd ((hP m).mpr hb) h
    simp [h, hf]

theorem cntHi6_split (T k : Nat) :
    ∀ j h, cntHi6 T (k + j) h = ∑ t ∈ Finset.range (2 ^ j), cntHi6 T k (h + t * 2 ^ k)
  | 0, h => by simp
  | j + 1, h => by
    rw [← Nat.add_assoc]
    show cntHi6 T (k + j) h + cntHi6 T (k + j) (h + 2 ^ (k + j)) = _
    rw [cntHi6_split T k j h, cntHi6_split T k j (h + 2 ^ (k + j)), pow_succ, mul_two,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [pow_add]
    ring

/-- The full count as the sum of its 16 slices, for an arbitrary table `T`; stating it with
`T` free keeps the kernel from evaluating any slice while it checks the total. -/
theorem cntHi6_ten (T : Nat) :
    cntHi6 T 10 0 = cntHi6 T 6 0 + cntHi6 T 6 64 + cntHi6 T 6 128 + cntHi6 T 6 192
      + cntHi6 T 6 256 + cntHi6 T 6 320 + cntHi6 T 6 384 + cntHi6 T 6 448 + cntHi6 T 6 512
      + cntHi6 T 6 576 + cntHi6 T 6 640 + cntHi6 T 6 704 + cntHi6 T 6 768 + cntHi6 T 6 832
      + cntHi6 T 6 896 + cntHi6 T 6 960 := by
  rw [show (10 : ℕ) = 6 + 4 from rfl, cntHi6_split]
  simp [Finset.sum_range_succ]

/-! ### 8. `signMap6OfMask` is a bijection onto alternating maps -/

/-- Inverse of `tripleIdx6` on `0..19`. -/
def tripOf6 : ℕ → Fin 6 × Fin 6 × Fin 6
  | 0 => (0, 1, 2) | 1 => (0, 1, 3) | 2 => (0, 1, 4) | 3 => (0, 1, 5) | 4 => (0, 2, 3)
  | 5 => (0, 2, 4) | 6 => (0, 2, 5) | 7 => (0, 3, 4) | 8 => (0, 3, 5) | 9 => (0, 4, 5)
  | 10 => (1, 2, 3) | 11 => (1, 2, 4) | 12 => (1, 2, 5) | 13 => (1, 3, 4) | 14 => (1, 3, 5)
  | 15 => (1, 4, 5) | 16 => (2, 3, 4) | 17 => (2, 3, 5) | 18 => (2, 4, 5)
  | _ => (3, 4, 5)

theorem tripOf6_tripleIdx6 : ∀ a b c : Fin 6, a < b → b < c →
    tripOf6 (tripleIdx6 a b c) = (a, b, c) := by
  decide +kernel

theorem tripleIdx6_lt : ∀ a b c : Fin 6, a < b → b < c → tripleIdx6 a b c < 20 := by
  decide +kernel

theorem tripleIdx6_tripOf6 : ∀ i, i < 20 →
    (tripOf6 i).1 < (tripOf6 i).2.1 ∧ (tripOf6 i).2.1 < (tripOf6 i).2.2 ∧
      tripleIdx6 (tripOf6 i).1 (tripOf6 i).2.1 (tripOf6 i).2.2 = i := by
  decide +kernel

/-- Binary number whose bit `i < k` is `f (s + i)`. -/
def hornerFrom (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, k + 1 => hornerBit (f s) (hornerFrom f (s + 1) k)

theorem testBit_hornerFrom (f : ℕ → Bool) :
    ∀ k s i, (hornerFrom f s k).testBit i = (decide (i < k) && f (s + i))
  | 0, s, i => by simp [hornerFrom]
  | k + 1, s, 0 => by
    show (hornerBit (f s) (hornerFrom f (s + 1) k)).testBit 0 = _
    rw [testBit_hornerBit_zero]
    simp
  | k + 1, s, i + 1 => by
    show (hornerBit (f s) (hornerFrom f (s + 1) k)).testBit (i + 1) = _
    rw [testBit_hornerBit_succ, testBit_hornerFrom f k (s + 1) i,
      show s + 1 + i = s + (i + 1) by omega]
    congr 1

theorem hornerFrom_lt (f : ℕ → Bool) : ∀ k s, hornerFrom f s k < 2 ^ k
  | 0, s => by simp [hornerFrom]
  | k + 1, s => by
    show hornerBit (f s) (hornerFrom f (s + 1) k) < 2 ^ (k + 1)
    rw [pow_succ, mul_comm]
    exact hornerBit_lt (hornerFrom_lt f k (s + 1))

/-- The 20-bit mask reading `χ` off the sorted triples of `Fin 6`. -/
def maskOfSignMap6 (χ : SignMap 6) : ℕ :=
  hornerFrom (fun i => χ (tripOf6 i).1 (tripOf6 i).2.1 (tripOf6 i).2.2) 0 20

theorem testBit_maskOfSignMap6 (χ : SignMap 6) (i : ℕ) :
    (maskOfSignMap6 χ).testBit i =
      (decide (i < 20) && χ (tripOf6 i).1 (tripOf6 i).2.1 (tripOf6 i).2.2) := by
  simp only [maskOfSignMap6, testBit_hornerFrom, Nat.zero_add]

theorem maskOfSignMap6_lt (χ : SignMap 6) : maskOfSignMap6 χ < 1048576 := by
  have h := hornerFrom_lt (fun i => χ (tripOf6 i).1 (tripOf6 i).2.1 (tripOf6 i).2.2) 20 0
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [h20] at h
  exact h

theorem prop16_signMap6OfMask_bijective :
    (∀ m : Fin 1048576, IsAlternating (signMap6OfMask m)) ∧
    (∀ χ : SignMap 6, IsAlternating χ → ∃! m : Fin 1048576, ∀ a b c : Fin 6,
      PairwiseDistinct3 a b c → signMap6OfMask m a b c = χ a b c) := by
  refine ⟨signMap6OfMask_isAlternating, fun χ hχ => ?_⟩
  refine ⟨⟨maskOfSignMap6 χ, maskOfSignMap6_lt χ⟩, ?_, ?_⟩
  · intro a b c hd
    have h1 : AgreeDistinct (signMap6OfMask ⟨maskOfSignMap6 χ, maskOfSignMap6_lt χ⟩)
        (altOfOrdered χ) := by
      rw [signMap6OfMask_eq]
      apply altOfOrdered_congr
      intro a b c hab hbc
      show (maskOfSignMap6 χ).testBit (tripleIdx6 a b c) = χ a b c
      simp [testBit_maskOfSignMap6, tripleIdx6_lt a b c hab hbc, tripOf6_tripleIdx6 a b c hab hbc]
    exact (h1 a b c hd).trans (altOfOrdered_self hχ a b c hd)
  · intro m' hm'
    apply Fin.ext
    show m'.val = maskOfSignMap6 χ
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_maskOfSignMap6]
    by_cases hi : i < 20
    · obtain ⟨hab, hbc, hidx⟩ := tripleIdx6_tripOf6 i hi
      have e1 := hm' (tripOf6 i).1 (tripOf6 i).2.1 (tripOf6 i).2.2
        ⟨hab.ne, (hab.trans hbc).ne, hbc.ne⟩
      rw [signMap6OfMask_sorted m' hab hbc, hidx] at e1
      rw [e1, decide_eq_true hi, Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and]
      refine Nat.testBit_lt_two_pow (lt_of_lt_of_le m'.isLt ?_)
      calc (1048576 : ℕ) = 2 ^ 20 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)

end ErdosSzekeres33
