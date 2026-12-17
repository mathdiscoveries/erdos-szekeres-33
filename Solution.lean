module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import ErdosSzekeres33

/-!
# Palomar Solution: Structural Pruning, Reduced-AX5 Equivalence, and Axiom Separations for the Erdős–Szekeres Heptagon Problem

Proves all 17 compared theorems of `Challenge.lean` via definitional and semantic bridges
to the unconditional pure-kernel Lean 4 library `ErdosSzekeres33` (`0 sorry`,
`0 native_decide`, standard axioms only).
-/

@[expose] public section

namespace ErdosSzekeres33Challenge

/-! ### 1. Planar Geometry on `ℝ × ℝ` (Byte-Identical to `Challenge.lean`) -/

/-- Exact signed doubled area `det(q - p, r - p)` of three points in `ℝ²`. -/
def orient2d (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- General position: no three pairwise distinct points of `P` are collinear. -/
def NoThreeCollinear (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → orient2d p q r ≠ 0

/-- Distinct `x`-coordinates across `P`. -/
def XDistinct (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1

/-- A finite planar point set `S` is in strictly convex position iff no point of `S`
lies in the convex hull of the remaining points of `S`. -/
def InConvexPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

/-- `P` contains no `k`-element subset in strictly convex position. -/
def NoConvexKGon (P : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∀ S : Finset (ℝ × ℝ), S ⊆ P → S.card = k → ¬ InConvexPosition S

/-- **Erdős–Szekeres Heptagon Conjecture (`ES(7) = 33`):**
Every `33`-point general-position finite subset of `ℝ²` contains a convex `7`-gon. -/
def ES7Conjecture : Prop :=
  ∀ P : Finset (ℝ × ℝ), P.card = 33 → NoThreeCollinear P → ¬ NoConvexKGon P 7

/-- The outer convex layer (set of extreme points) of a finite planar point set `P`. -/
noncomputable def outerLayer (P : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  open Classical in
  P.filter (fun x => x ∉ convexHull ℝ ((P.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))

/-- Fuel-bounded recursive convex-layer peeling of `P`. -/
noncomputable def convexLayerSizesFuel : ℕ → Finset (ℝ × ℝ) → List ℕ
  | 0, _ => []
  | fuel + 1, P =>
      open Classical in
      if P.Nonempty then
        let A := outerLayer P
        A.card :: convexLayerSizesFuel fuel (P \ A)
      else []

/-- Sequence of convex-layer cardinalities `(h₁, …, hᵣ)` obtained by repeatedly peeling
`outerLayer`. -/
noncomputable def convexLayerSizes (P : Finset (ℝ × ℝ)) : List ℕ :=
  convexLayerSizesFuel P.card P

/-- Strict `x`-monotone cup: strictly increasing `x`-coordinates and strictly positive
consecutive orientations. -/
def IsCup (L : List (ℝ × ℝ)) : Prop :=
  (∀ i : ℕ, (h : i + 1 < L.length) → (L[i]'(Nat.lt_of_succ_lt h)).1 < (L[i + 1]'h).1) ∧
  ∀ i : ℕ, (h : i + 2 < L.length) →
    0 < orient2d (L[i]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))
      (L[i + 1]'(Nat.lt_of_succ_lt h)) (L[i + 2]'h)

/-- Strict `x`-monotone cap: strictly increasing `x`-coordinates and strictly negative
consecutive orientations. -/
def IsCap (L : List (ℝ × ℝ)) : Prop :=
  (∀ i : ℕ, (h : i + 1 < L.length) → (L[i]'(Nat.lt_of_succ_lt h)).1 < (L[i + 1]'h).1) ∧
  ∀ i : ℕ, (h : i + 2 < L.length) →
    orient2d (L[i]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))
      (L[i + 1]'(Nat.lt_of_succ_lt h)) (L[i + 2]'h) < 0

/-- `P` contains no `a`-point cup. -/
def NoCup (P : Finset (ℝ × ℝ)) (a : ℕ) : Prop :=
  ∀ L : List (ℝ × ℝ), L.length = a → (∀ p ∈ L, p ∈ P) → ¬ IsCup L

/-- `P` contains no `b`-point cap. -/
def NoCap (P : Finset (ℝ × ℝ)) (b : ℕ) : Prop :=
  ∀ L : List (ℝ × ℝ), L.length = b → (∀ p ∈ L, p ∈ P) → ¬ IsCap L

/-- Central projection `Φ̃(x, y) = (x / y, -1 / y)` on `{y > 0}`. -/
noncomputable def centralProj (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / p.2, -1 / p.2)

/-- An outward chain in cluster `A` is a list of points of `A` whose central projection
forms a strict `x`-monotone cap. -/
def IsOutwardChain (A : Finset (ℝ × ℝ)) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p ∈ A) ∧ IsCap (L.map centralProj)

/-- Adapted Valtr cluster frame for `A` against the union `K` of all other clusters. -/
def ValtrClusterInFrame (A K : Finset (ℝ × ℝ)) : Prop :=
  A.Nonempty ∧
  (∀ p ∈ A, 0 < p.2) ∧
  NoThreeCollinear (A ∪ K) ∧
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → orient2d p q (0, 0) ≠ 0) ∧
  (∀ p ∈ A, ∀ q ∈ A, (centralProj p).1 < (centralProj q).1 →
    ∀ z ∈ K, orient2d p q z < 0)

/-! ### 2. Convex-Layer Signature Compositions -/

/-- Valid convex-layer composition `(h₁, …, hᵣ)` of `totalN` points avoiding convex
`forbidK`-gons (`3 ≤ hᵢ ≤ forbidK - 1` for `i < r`, `1 ≤ hᵣ ≤ forbidK - 1`). -/
def ValidLayerSignature (totalN forbidK : ℕ) (L : List ℕ) : Prop :=
  L ≠ [] ∧
  L.sum = totalN ∧
  (∀ i : ℕ, (h : i + 1 < L.length) →
    3 ≤ L[i]'(Nat.lt_of_succ_lt h) ∧ L[i]'(Nat.lt_of_succ_lt h) ≤ forbidK - 1) ∧
  (∀ h : L.length > 0,
    1 ≤ L[L.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) ∧
    L[L.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) ≤ forbidK - 1)

/-- Whether a composition has an inner `6`-gon layer (`hᵢ = 6` for some `i ≥ 1`). -/
def hasInnerSixGon (L : List ℕ) : Bool :=
  match L with
  | [] => false
  | _ :: rest => rest.any (· == 6)

/-- Whether all layers of a composition have size at least `3`. -/
def allLayersGeThree (L : List ℕ) : Bool :=
  L.all (· ≥ 3)

/-- Number of non-zero anchored offset sub-cubes `∏_{i ≥ 1} (hᵢ - 1)` for a composition. -/
def dumitruSubcubes (L : List ℕ) : ℕ :=
  match L with
  | [] => 0
  | _ :: rest => rest.foldl (fun acc h => acc * (h - 1)) 1

/-- Number of sub-cubes surviving `wᵢ ≠ 5` elimination on inner `6`-gon layers. -/
def survivingSubcubes (L : List ℕ) : ℕ :=
  match L with
  | [] => 0
  | _ :: rest => rest.foldl (fun acc h => acc * (if h == 6 then 4 else h - 1)) 1

/-! ### 3. Combinatorial Chirotopes & Orientation Axiom Hierarchy -/

/-- An orientation table on ordered triples of `Fin n` (`true` = `+1`, `false` = `-1`). -/
abbrev SignMap (n : ℕ) := Fin n → Fin n → Fin n → Bool

/-- Pairwise distinctness of three indices. -/
abbrev PairwiseDistinct3 {n : ℕ} (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Pairwise distinctness of five indices. -/
abbrev PairwiseDistinct5 {n : ℕ} (p1 p2 p3 p4 p5 : Fin n) : Prop :=
  p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧
  p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧
  p3 ≠ p4 ∧ p3 ≠ p5 ∧
  p4 ≠ p5

/-- Alternating antisymmetry on pairwise distinct triples (Tier 0). -/
def IsAlternating {n : ℕ} (χ : SignMap n) : Prop :=
  (∀ a b c : Fin n, PairwiseDistinct3 a b c → χ b c a = χ a b c) ∧
  (∀ a b c : Fin n, PairwiseDistinct3 a b c → χ a c b = !χ a b c)

/-- Cyclic 4-tuple orientation pattern `(χ(a,b,c), χ(b,c,d), χ(c,d,a), χ(d,a,b))`. -/
def cyc4Pattern {n : ℕ} (χ : SignMap n) (a b c d : Fin n) : Bool × Bool × Bool × Bool :=
  (χ a b c, χ b c d, χ c d a, χ d a b)

/-- Forbidden alternating 4-tuple patterns (`+-+-` and `-+-+`) ruled out by `geo4`. -/
def isForbiddenCyc4 (p : Bool × Bool × Bool × Bool) : Bool :=
  (p == (true, false, true, false)) || (p == (false, true, false, true))

/-- The 6 convex 4-tuple patterns on `(a, b, c, d)`. -/
def isConvexCyc4 (p : Bool × Bool × Bool × Bool) : Bool :=
  (p == (true, true, true, true)) ||
  (p == (false, false, false, false)) ||
  (p == (true, true, false, false)) ||
  (p == (false, false, true, true)) ||
  (p == (false, true, true, false)) ||
  (p == (true, false, false, true))

/-- Tier A (`geo4` / generalized signotopes): no sorted 4-tuple has pattern `+-+-` or `-+-+`. -/
def SatisfiesGeo4 {n : ℕ} (χ : SignMap n) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → isForbiddenCyc4 (cyc4Pattern χ a b c d) = false

/-- Full Knuth CC Axiom 5 over all `P(n, 5)` ordered 5-tuples of distinct indices. -/
def SatisfiesAX5Full {n : ℕ} (χ : SignMap n) : Prop :=
  ∀ p1 p2 p3 p4 p5 : Fin n, PairwiseDistinct5 p1 p2 p3 p4 p5 →
    χ p1 p2 p3 = true → χ p1 p2 p4 = true → χ p1 p2 p5 = true →
    χ p1 p3 p4 = true → χ p1 p4 p5 = true →
    χ p1 p3 p5 = true

/-- Reduced AX5 loop restricting `p3 < p4` and `p3 < p5` (`P(n, 5) / 3` tuples). -/
def SatisfiesAX5Reduced {n : ℕ} (χ : SignMap n) : Prop :=
  ∀ p1 p2 p3 p4 p5 : Fin n, PairwiseDistinct5 p1 p2 p3 p4 p5 →
    p3 < p4 → p3 < p5 →
    χ p1 p2 p3 = true → χ p1 p2 p4 = true → χ p1 p2 p5 = true →
    χ p1 p3 p4 = true → χ p1 p4 p5 = true →
    χ p1 p3 p5 = true

/-- Knuth CC-systems: alternating + `geo4` + full `AX5`. -/
def IsCCSystem {n : ℕ} (χ : SignMap n) : Prop :=
  IsAlternating χ ∧ SatisfiesGeo4 χ ∧ SatisfiesAX5Full χ

/-- Rank-3 signotope monotonicity check on a sorted 4-tuple. -/
def isSignotopeQuad (s0 s1 s2 s3 : Bool) : Bool :=
  let c01 : Nat := if s0 != s1 then 1 else 0
  let c12 : Nat := if s1 != s2 then 1 else 0
  let c23 : Nat := if s2 != s3 then 1 else 0
  c01 + c12 + c23 ≤ 1

/-- Rank-3 signotope predicate on `Fin n`. -/
def IsRank3Signotope {n : ℕ} (χ : SignMap n) : Prop :=
  IsAlternating χ ∧
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    isSignotopeQuad (χ a b c) (χ a b d) (χ a c d) (χ b c d) = true

/-- A `k`-element subset `S ⊆ Fin n` is a convex `k`-gon in `χ` iff every 4-subset is convex. -/
def IsConvexKGonChirotope {n : ℕ} (χ : SignMap n) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  S.card = k ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    isConvexCyc4 (cyc4Pattern χ a b c d) = true

/-- `χ` contains no convex `k`-gon. -/
def NoConvexKGonChirotope {n : ℕ} (χ : SignMap n) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), ¬ IsConvexKGonChirotope χ S k

/-- Canonical alternating extension of a strictly-ordered triple predicate on `Fin n`. -/
def altOfOrdered {n : ℕ} (f : Fin n → Fin n → Fin n → Bool) (a b c : Fin n) : Bool :=
  if a < b then
    if b < c then f a b c
    else if a < c then !f a c b
    else f c a b
  else
    if a < c then !f b a c
    else if b < c then f b c a
    else !f c b a

/-- Canonical sorted 3-subset of `Fin n` used as a SAT variable. -/
abbrev OrdTriple (n : ℕ) := { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- Signed SAT literal `(var, isPositive)` on canonical ordered triples of `Fin n`. -/
abbrev Lit (n : ℕ) := OrdTriple n × Bool

/-- Canonical signed literal representing `χ(a, b, c)` (negated when `pos = false`). -/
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

/-- Normalized 6-literal Knuth AX5 clause for an ordered 5-tuple `(p1, p2, p3, p4, p5)`. -/
def ax5Clause {n : ℕ} (p1 p2 p3 p4 p5 : Fin n) (hd : PairwiseDistinct5 p1 p2 p3 p4 p5) :
    Finset (Lit n) :=
  let ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hd
  { litOf p1 p2 p3 ⟨h12, h13, h23⟩ false,
    litOf p1 p2 p4 ⟨h12, h14, h24⟩ false,
    litOf p1 p2 p5 ⟨h12, h15, h25⟩ false,
    litOf p1 p3 p4 ⟨h13, h14, h34⟩ false,
    litOf p1 p4 p5 ⟨h14, h15, h45⟩ false,
    litOf p1 p3 p5 ⟨h13, h15, h35⟩ true }

/-- All ordered 5-tuples of pairwise distinct elements of `Fin n`. -/
def fullTuples5 (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t =>
    PairwiseDistinct5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

/-- Reduced 5-tuples restricting `p3 < p4` and `p3 < p5`. -/
def reducedTuples5 (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t =>
    PairwiseDistinct5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      t.2.2.1 < t.2.2.2.1 ∧ t.2.2.1 < t.2.2.2.2)

/-- Exact set of full Knuth AX5 6-literal clauses for `n` points. -/
def fullAX5Clauses (n : ℕ) : Finset (Finset (Lit n)) :=
  (fullTuples5 n).attach.image (fun t =>
    ax5Clause t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2
      (Finset.mem_filter.mp (t.2 : t.1 ∈ Finset.univ.filter _)).2)

/-- Exact set of reduced AX5 6-literal clauses for `n` points. -/
def reducedAX5Clauses (n : ℕ) : Finset (Finset (Lit n)) :=
  (reducedTuples5 n).attach.image (fun t =>
    ax5Clause t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2
      (Finset.mem_filter.mp (t.2 : t.1 ∈ Finset.univ.filter _)).2.1)

/-- The 29 fixed unit clauses of the anchored `w_i = 5` wedge on `Fin 7`
(`0` = anchor, `1..6` = convex `6`-gon layer). -/
def SatisfiesDumitruW5Fixed (χ : SignMap 7) : Prop :=
  (∀ u v w : Fin 7, 1 ≤ u.val → u < v → v < w → χ u v w = true) ∧
  (∀ x : Fin 7, 2 ≤ x.val → χ 0 1 x = true) ∧
  (∀ x : Fin 7, 2 ≤ x.val → x.val ≤ 5 → χ 0 x 6 = true)

/-- The `2^6 = 64` alternating completions of the 6 free triples `(0, x, y)` (`2 ≤ x < y ≤ 5`)
of the anchored `w_i = 5` wedge on `Fin 7`. -/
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

/-- Count of `w5Completion` masks in `Fin 64` satisfying a predicate `P`. -/
noncomputable def countW5 (P : SignMap 7 → Prop) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (Fin 64)).filter (fun m => P (w5Completion m))).card

/-- Canonical bijection from `Fin 1024` onto all `2^10 = 1,024` alternating triple systems
on `Fin 5`. -/
def signMap5OfMask (m : Fin 1024) : SignMap 5 :=
  let v := m.val
  altOfOrdered (fun a b c =>
    match a.val, b.val, c.val with
    | 0, 1, 2 => v.testBit 0 | 0, 1, 3 => v.testBit 1 | 0, 1, 4 => v.testBit 2
    | 0, 2, 3 => v.testBit 3 | 0, 2, 4 => v.testBit 4 | 0, 3, 4 => v.testBit 5
    | 1, 2, 3 => v.testBit 6 | 1, 2, 4 => v.testBit 7 | 1, 3, 4 => v.testBit 8
    | _, _, _ => v.testBit 9)

/-- Count of `n = 5` alternating triple systems in `Fin 1024` satisfying a predicate `P`. -/
noncomputable def countMasks5 (P : SignMap 5 → Prop) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (Fin 1024)).filter (fun m => P (signMap5OfMask m))).card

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

/-- Count of convex `4`-subsets of `Fin n` under `χ : SignMap n`. -/
noncomputable def countConvex4Subsets {n : ℕ} (χ : SignMap n) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => IsConvexKGonChirotope χ S 4)).card

/-! ### 4. Bridge Lemmas Connecting `ErdosSzekeres33Challenge` to `ErdosSzekeres33` -/

private lemma convexLayerSizesFuel_eq :
    ∀ (fuel : ℕ) (P : Finset (ℝ × ℝ)), P.card ≤ fuel →
      convexLayerSizesFuel fuel P = ErdosSzekeres33.convexLayerSizes P := by
  intro fuel
  induction fuel with
  | zero =>
    intro P hP
    have hempty : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hempty
    unfold convexLayerSizesFuel ErdosSzekeres33.convexLayerSizes
    simp
  | succ k ih =>
    intro P hP
    unfold convexLayerSizesFuel ErdosSzekeres33.convexLayerSizes
    by_cases hne : P.Nonempty
    · simp only [hne, ↓reduceIte, ↓reduceDIte]
      have hsub : ErdosSzekeres33.outerLayer P ⊆ P := ErdosSzekeres33.outerLayer_subset P
      have hpos : 0 < (ErdosSzekeres33.outerLayer P).card :=
        Finset.card_pos.mpr (ErdosSzekeres33.outerLayer_nonempty hne)
      have hlt : (P \ ErdosSzekeres33.outerLayer P).card < P.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have := Finset.card_le_card hsub
        omega
      congr 1
      exact ih (P \ ErdosSzekeres33.outerLayer P) (by omega)
    · simp only [hne, ↓reduceIte, ↓reduceDIte]

private lemma convexLayerSizes_eq (P : Finset (ℝ × ℝ)) :
    convexLayerSizes P = ErdosSzekeres33.convexLayerSizes P :=
  convexLayerSizesFuel_eq P.card P le_rfl

private lemma finset_card_filter_finRange {n : ℕ} (P : Fin n → Prop) (p : Fin n → Bool)
    (hiff : ∀ m : Fin n, p m = true ↔ P m) :
    (open Classical in ((Finset.univ : Finset (Fin n)).filter P).card) =
      ((List.finRange n).filter p).length := by
  classical
  have h1 : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  rw [← List.toFinset_card_of_nodup h1]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, hiff]

private lemma checkGeo4_iff {n : ℕ} (χ : SignMap n) :
    ErdosSzekeres33.checkGeo4 n χ = true ↔ SatisfiesGeo4 χ := by
  simp only [ErdosSzekeres33.checkGeo4, List.all_eq_true, List.mem_finRange,
    ErdosSzekeres33.mem_drop_finRange_iff, Bool.not_eq_true', true_implies]
  constructor
  · intro h a b c d hab hbc hcd; exact h a b hab c hbc d hcd
  · intro h a b hab c hbc d hcd; exact h a b c d hab hbc hcd

private lemma checkAX5Reduced_iff {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ) :
    ErdosSzekeres33.checkAX5Reduced n χ = true ↔ SatisfiesAX5Full χ := by
  have heq : SatisfiesAX5Reduced χ ↔ SatisfiesAX5Full χ :=
    ErdosSzekeres33.thm2_1_reduced_ax5_equiv_full χ hχ
  rw [← heq]
  simp only [ErdosSzekeres33.checkAX5Reduced, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h p1 p2 p3 p4 p5 hd h34 h35 hp1 hp2 hp3 hp4 hp5
    rcases hd with ⟨h12, h13, h14, h15, h23, h24, h25, _, _, h45⟩
    have hc := h p1 p2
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
  · intro h p1 p2
    split_ifs with h12
    · rfl
    · rw [List.all_eq_true]; intro p3 _
      split_ifs with h3
      · rfl
      · rw [List.all_eq_true]; intro p4 hp4
        have h34 : p3 < p4 := ErdosSzekeres33.mem_drop_finRange_iff (a := p3) (b := p4) |>.mp hp4
        split_ifs with h4
        · rfl
        · rw [List.all_eq_true]; intro p5 hp5
          have h35 : p3 < p5 := ErdosSzekeres33.mem_drop_finRange_iff (a := p3) (b := p5) |>.mp hp5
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

private lemma checkAllQuadsConvex7_iff (χ : SignMap 7) :
    ErdosSzekeres33.checkAllQuadsConvex 7 χ = true ↔ IsConvexKGonChirotope χ Finset.univ 7 := by
  simp only [ErdosSzekeres33.checkAllQuadsConvex, List.all_eq_true, List.mem_finRange,
    ErdosSzekeres33.mem_drop_finRange_iff, true_implies, IsConvexKGonChirotope, Finset.card_univ,
    Fintype.card_fin, Finset.mem_univ, true_and]
  constructor
  · intro h a b c d hab hbc hcd; exact h a b hab c hbc d hcd
  · intro h a b hab c hbc d hcd; exact h a b c d hab hbc hcd

private lemma checkSignotope5_iff (χ : SignMap 5) (hχ : IsAlternating χ) :
    ErdosSzekeres33.checkSignotope5 χ = true ↔ IsRank3Signotope χ := by
  simp only [ErdosSzekeres33.checkSignotope5, List.all_eq_true, List.mem_finRange,
    ErdosSzekeres33.mem_drop_finRange_iff, true_implies, IsRank3Signotope, hχ, true_and]
  constructor
  · intro h a b c d hab hbc hcd; exact h a b hab c hbc d hcd
  · intro h a b hab c hbc d hcd; exact h a b c d hab hbc hcd

private lemma checkNoConvex4On5_iff (χ : SignMap 5) :
    ErdosSzekeres33.checkNoConvex4On5 χ = true ↔ NoConvexKGonChirotope χ 4 := by
  simp only [ErdosSzekeres33.checkNoConvex4On5, List.all_eq_true, List.mem_finRange,
    ErdosSzekeres33.mem_drop_finRange_iff, Bool.not_eq_true', true_implies]
  constructor
  · intro h S ⟨hcard, hconv⟩
    rcases ErdosSzekeres33.finset_card4_exists_lt hcard with
      ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩
    have h1 : isConvexCyc4 (cyc4Pattern χ a b c d) = false := h a b hab c hbc d hcd
    have h2 := hconv a ha b hb c hc d hd hab hbc hcd
    rw [h1] at h2; cases h2
  · intro hno4 a b hab c hbc d hcd
    by_contra hne
    have hct : isConvexCyc4 (cyc4Pattern χ a b c d) = true := Bool.eq_true_of_not_eq_false hne
    let S : Finset (Fin 5) := {a, b, c, d}
    have hScard : S.card = 4 := by
      simp [S, hab.ne, (lt_trans hab hbc).ne, (lt_trans (lt_trans hab hbc) hcd).ne,
            hbc.ne, (lt_trans hbc hcd).ne, hcd.ne]
    apply hno4 S
    refine ⟨hScard, ?_⟩
    intro x hx y hy z hz w hw hxy hyz hzw
    rcases ErdosSzekeres33.ordered4_eq_of_mem hab hbc hcd hxy hyz hzw hx hy hz hw with
      ⟨rfl, rfl, rfl, rfl⟩
    exact hct

private lemma countConvex4Subsets_eq {n : ℕ} (χ : SignMap n) :
    countConvex4Subsets χ = ErdosSzekeres33.countConvex4Sets n χ := by
  classical
  -- Bijection between convex 4-element Finsets and ordered 4-tuples a < b < c < d in countConvex4Sets.
  let tuples : List (Fin n × Fin n × Fin n × Fin n) :=
    (List.finRange n).flatMap fun a =>
    ((List.finRange n).drop (a.val + 1)).flatMap fun b =>
    ((List.finRange n).drop (b.val + 1)).flatMap fun c =>
    ((List.finRange n).drop (c.val + 1)).filterMap fun d =>
      if isConvexCyc4 (cyc4Pattern χ a b c d) then some (a, b, c, d) else none
  have hlen : ErdosSzekeres33.countConvex4Sets n χ = tuples.length := by
    unfold ErdosSzekeres33.countConvex4Sets
    dsimp only [tuples]
    have hfm : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ),
        (∀ x ∈ l, (f x).length = (g x).length) → (l.flatMap f).length = (l.flatMap g).length := by
      intro α β γ l f g hfg
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.length_append]
        rw [hfg hd (by simp), ih (fun x hx => hfg x (by simp [hx]))]
    have hfilt : ∀ (l : List (Fin n)) (p : Fin n → Bool) (g : Fin n → Fin n × Fin n × Fin n × Fin n),
        (l.filterMap (fun d => if p d then some () else none)).length =
        (l.filterMap (fun d => if p d then some (g d) else none)).length := by
      intro l p g
      induction l with
      | nil => rfl
      | cons d ds ih =>
        cases hp : p d <;> simp [hp, ih]
    exact hfm _ _ _ (fun a _ => hfm _ _ _ (fun b _ => hfm _ _ _ (fun c _ => hfilt _ _ _)))
  have hnodup : tuples.Nodup := by
    have hdrop_nd : ∀ k : ℕ, ((List.finRange n).drop k).Nodup :=
      fun _ => (List.nodup_finRange n).drop
    dsimp only [tuples]
    rw [List.nodup_flatMap]; refine ⟨?_, ?_⟩
    · intro a _
      rw [List.nodup_flatMap]; refine ⟨?_, ?_⟩
      · intro b _
        rw [List.nodup_flatMap]; refine ⟨?_, ?_⟩
        · intro c _
          refine (hdrop_nd (c.val + 1)).filterMap ?_
          intro d1 d2 _ h1 h2
          by_cases hc1 : isConvexCyc4 (cyc4Pattern χ a b c d1) = true
          · by_cases hc2 : isConvexCyc4 (cyc4Pattern χ a b c d2) = true
            · simp only [hc1, ↓reduceIte] at h1
              simp only [hc2, ↓reduceIte] at h2
              have heq := Option.some.inj (h1.trans h2.symm)
              exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
            · simp only [hc2] at h2; cases h2
          · simp only [hc1] at h1; cases h1
        · refine (hdrop_nd (b.val + 1)).imp_of_mem (fun {c1 c2} _ _ hne t ht1 ht2 => by
            simp only [List.mem_filterMap] at ht1 ht2
            rcases ht1 with ⟨d1, _, h1⟩; rcases ht2 with ⟨d2, _, h2⟩
            by_cases hc1 : isConvexCyc4 (cyc4Pattern χ a b c1 d1) = true
            · by_cases hc2 : isConvexCyc4 (cyc4Pattern χ a b c2 d2) = true
              · simp only [hc1, ↓reduceIte] at h1
                simp only [hc2, ↓reduceIte] at h2
                have heq := Option.some.inj (h1.trans h2.symm)
                exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
              · simp only [hc2] at h2; cases h2
            · simp only [hc1] at h1; cases h1)
      · refine (hdrop_nd (a.val + 1)).imp_of_mem (fun {b1 b2} _ _ hne t ht1 ht2 => by
          simp only [List.mem_flatMap, List.mem_filterMap] at ht1 ht2
          rcases ht1 with ⟨c1, _, d1, _, h1⟩; rcases ht2 with ⟨c2, _, d2, _, h2⟩
          by_cases hc1 : isConvexCyc4 (cyc4Pattern χ a b1 c1 d1) = true
          · by_cases hc2 : isConvexCyc4 (cyc4Pattern χ a b2 c2 d2) = true
            · simp only [hc1, ↓reduceIte] at h1
              simp only [hc2, ↓reduceIte] at h2
              have heq := Option.some.inj (h1.trans h2.symm)
              exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1
            · simp only [hc2] at h2; cases h2
          · simp only [hc1] at h1; cases h1)
    · refine (List.nodup_finRange n).imp_of_mem (fun {a1 a2} _ _ hne t ht1 ht2 => by
        simp only [List.mem_flatMap, List.mem_filterMap] at ht1 ht2
        rcases ht1 with ⟨b1, _, c1, _, d1, _, h1⟩; rcases ht2 with ⟨b2, _, c2, _, d2, _, h2⟩
        by_cases hc1 : isConvexCyc4 (cyc4Pattern χ a1 b1 c1 d1) = true
        · by_cases hc2 : isConvexCyc4 (cyc4Pattern χ a2 b2 c2 d2) = true
          · simp only [hc1, ↓reduceIte] at h1
            simp only [hc2, ↓reduceIte] at h2
            have heq := Option.some.inj (h1.trans h2.symm)
            exact hne (Prod.mk.inj heq).1
          · simp only [hc2] at h2; cases h2
        · simp only [hc1] at h1; cases h1)
  have hmem_t : ∀ t : Fin n × Fin n × Fin n × Fin n,
      t ∈ tuples ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
        isConvexCyc4 (cyc4Pattern χ t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
    rintro ⟨a, b, c, d⟩
    simp only [tuples, List.mem_flatMap, List.mem_finRange, ErdosSzekeres33.mem_drop_finRange_iff,
      List.mem_filterMap, true_and]
    constructor
    · rintro ⟨a', b', hab', c', hbc', d', hcd', hopt⟩
      by_cases hc : isConvexCyc4 (cyc4Pattern χ a' b' c' d') = true
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
        rcases hopt with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hab', hbc', hcd', hc⟩
      · simp only [hc] at hopt; cases hopt
    · rintro ⟨hab, hbc, hcd, hc⟩
      exact ⟨a, b, hab, c, hbc, d, hcd, by simp [hc]⟩
  rw [hlen, ← List.toFinset_card_of_nodup hnodup]
  unfold countConvex4Subsets
  symm
  apply Finset.card_bij (fun t _ => ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)))
  · rintro ⟨a, b, c, d⟩ ht
    rw [List.mem_toFinset, hmem_t] at ht
    rcases ht with ⟨hab, hbc, hcd, hc⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [hab.ne, (lt_trans hab hbc).ne, (lt_trans (lt_trans hab hbc) hcd).ne,
            hbc.ne, (lt_trans hbc hcd).ne, hcd.ne]
    · intro x hx y hy z hz w hw hxy hyz hzw
      rcases ErdosSzekeres33.ordered4_eq_of_mem hab hbc hcd hxy hyz hzw hx hy hz hw with
        ⟨rfl, rfl, rfl, rfl⟩
      exact hc
  · rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 heq
    rw [List.mem_toFinset, hmem_t] at h1 h2
    have hm : ∀ x ∈ ({a1, b1, c1, d1} : Finset (Fin n)), x ∈ ({a2, b2, c2, d2} : Finset (Fin n)) := by
      intro x hx; rwa [← heq]
    rcases ErdosSzekeres33.ordered4_eq_of_mem h2.1 h2.2.1 h2.2.2.1 h1.1 h1.2.1 h1.2.2.1
      (hm a1 (by simp)) (hm b1 (by simp)) (hm c1 (by simp)) (hm d1 (by simp)) with
      ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · intro S hS
    rw [Finset.mem_filter] at hS
    rcases hS.2 with ⟨hcard, hconv⟩
    rcases ErdosSzekeres33.finset_card4_exists_lt hcard with
      ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩
    refine ⟨(a, b, c, d), ?_, ?_⟩
    · rw [List.mem_toFinset, hmem_t]
      exact ⟨hab, hbc, hcd, hconv a ha b hb c hc d hd hab hbc hcd⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · rw [hcard]
        simp [hab.ne, (lt_trans hab hbc).ne, (lt_trans (lt_trans hab hbc) hcd).ne,
              hbc.ne, (lt_trans hbc hcd).ne, hcd.ne]

/-! ### 5. Proofs of All 17 Compared Theorems -/

theorem thm1_1_layer_bounds {P : Finset (ℝ × ℝ)}
    (hcard : P.card = 33) (hgp : NoThreeCollinear P) (hno7 : NoConvexKGon P 7) :
    ValidLayerSignature 33 7 (convexLayerSizes P) ∧
    6 ≤ (convexLayerSizes P).length ∧ (convexLayerSizes P).length ≤ 11 := by
  rw [convexLayerSizes_eq]
  exact ErdosSzekeres33.thm1_1_layer_bounds hcard hgp hno7

theorem thm1_1_census_33 :
    ∃ S : Finset (List ℕ),
      (∀ L : List ℕ, L ∈ S ↔ ValidLayerSignature 33 7 L) ∧
      ((S.filter (fun L => L.length = 6)).card,
       (S.filter (fun L => L.length = 7)).card,
       (S.filter (fun L => L.length = 8)).card,
       (S.filter (fun L => L.length = 9)).card,
       (S.filter (fun L => L.length = 10)).card,
       (S.filter (fun L => L.length = 11)).card) = (56, 2254, 9584, 8893, 1912, 66) ∧
      S.card = 22765 ∧
      ((S.filter (fun L => allLayersGeThree L && L.length == 6)).card,
       (S.filter (fun L => allLayersGeThree L && L.length == 7)).card,
       (S.filter (fun L => allLayersGeThree L && L.length == 8)).card,
       (S.filter (fun L => allLayersGeThree L && L.length == 9)).card,
       (S.filter (fun L => allLayersGeThree L && L.length == 10)).card,
       (S.filter (fun L => allLayersGeThree L && L.length == 11)).card) =
        (56, 1918, 5328, 2598, 220, 1) ∧
      (S.filter (fun L => allLayersGeThree L)).card = 10121 ∧
      (S.filter (fun L => allLayersGeThree L && hasInnerSixGon L)).card = 6792 ∧
      (S.filter (fun L => hasInnerSixGon L)).card = 15026 ∧
      (∑ L ∈ S.filter (fun L => allLayersGeThree L), dumitruSubcubes L) = 20342705 ∧
      (∑ L ∈ S.filter (fun L => allLayersGeThree L),
        (dumitruSubcubes L - survivingSubcubes L)) = 3748896 := by
  let S_of (minLast r : ℕ) : Finset (List ℕ) := (ErdosSzekeres33.genComps minLast 6 r 33).toFinset
  let S : Finset (List ℕ) :=
    S_of 1 6 ∪ S_of 1 7 ∪ S_of 1 8 ∪ S_of 1 9 ∪ S_of 1 10 ∪ S_of 1 11
  have hmem_S_of : ∀ (minLast r : ℕ) (hmin : minLast ≤ 6) (L : List ℕ),
      L ∈ S_of minLast r ↔
        L.length = r ∧ L ≠ [] ∧ L.sum = 33 ∧
        (∀ i : ℕ, (h : i + 1 < L.length) → 3 ≤ L[i]'(by omega) ∧ L[i]'(by omega) ≤ 6) ∧
        (∀ h : L.length > 0, minLast ≤ L[L.length - 1]'(by omega) ∧ L[L.length - 1]'(by omega) ≤ 6) := by
    intro minLast r hmin L
    simp only [S_of, List.mem_toFinset]
    exact ErdosSzekeres33.mem_genComps_iff hmin (by omega)
  have hval_len : ∀ L : List ℕ, ValidLayerSignature 33 7 L → 6 ≤ L.length ∧ L.length ≤ 11 := by
    intro L hval
    have hle_sum : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ 6) → xs.sum ≤ 6 * xs.length := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.sum_cons, List.length_cons]
        have h1 := hxs hd (by simp)
        have h2 := ih (fun x hx => hxs x (by simp [hx]))
        omega
    have hall6 : ∀ x ∈ L, x ≤ 6 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      by_cases hlast : i + 1 < L.length
      · exact (hval.2.2.1 i hlast).2
      · have heq : i = L.length - 1 := by omega
        subst heq; exact (hval.2.2.2 (by omega)).2
    have hge_sum : ∀ xs : List ℕ, xs ≠ [] →
        (∀ i : ℕ, (h : i + 1 < xs.length) → 3 ≤ xs[i]'(by omega)) →
        (∀ h : xs.length > 0, 1 ≤ xs[xs.length - 1]'(by omega)) →
        3 * (xs.length - 1) + 1 ≤ xs.sum := by
      intro xs; induction xs with
      | nil => intro h; exact absurd rfl h
      | cons hd tl ih =>
        intro _ hpre hlast
        cases tl with
        | nil => simp only [List.length_singleton, Nat.sub_self, mul_zero, zero_add,
            List.sum_singleton]; exact hlast (by simp)
        | cons hd2 tl2 =>
          have hhd : 3 ≤ hd := hpre 0 (by simp)
          have htl := ih (List.cons_ne_nil _ _) (fun i hi => hpre (i + 1) (by simpa using hi))
            (fun _ => by simpa using hlast (by simp))
          simp only [List.length_cons, List.sum_cons] at htl ⊢; omega
    have h6 := hle_sum L hall6
    have h3 := hge_sum L hval.1 (fun i hi => (hval.2.2.1 i hi).1) (fun h => (hval.2.2.2 h).1)
    rw [hval.2.1] at h6 h3
    omega
  have hS_iff : ∀ L : List ℕ, L ∈ S ↔ ValidLayerSignature 33 7 L := by
    intro L
    simp only [S, Finset.mem_union, hmem_S_of 1 _ (by omega)]
    constructor
    · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.2
    · intro hval
      have hlen := hval_len L hval
      have : L.length = 6 ∨ L.length = 7 ∨ L.length = 8 ∨ L.length = 9 ∨
             L.length = 10 ∨ L.length = 11 := by omega
      rcases this with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hval⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hval⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hval⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hval⟩))
      · exact Or.inl (Or.inr ⟨h, hval⟩)
      · exact Or.inr ⟨h, hval⟩
  have hS_filt_len : ∀ r : ℕ, 6 ≤ r → r ≤ 11 → S.filter (fun L => L.length = r) = S_of 1 r := by
    intro r hr1 hr2
    ext L
    simp only [Finset.mem_filter, hS_iff, hmem_S_of 1 r (by omega), ValidLayerSignature]
    tauto
  have hS_filt_ge3_len : ∀ r : ℕ, 6 ≤ r → r ≤ 11 →
      S.filter (fun L => allLayersGeThree L && L.length == r) = S_of 3 r := by
    intro r hr1 hr2
    ext L
    simp only [Finset.mem_filter, Bool.and_eq_true, beq_iff_eq, hS_iff, hmem_S_of 3 r (by omega),
      allLayersGeThree, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hne, hsum, hpre, hlast⟩, hall3, hlen⟩
      refine ⟨hlen, hne, hsum, hpre, fun hpos =>
        ⟨hall3 L[L.length - 1] (List.getElem_mem _), (hlast hpos).2⟩⟩
    · rintro ⟨hlen, hne, hsum, hpre, hlast⟩
      refine ⟨⟨hne, hsum, hpre, fun hpos => ⟨by have := (hlast hpos).1; omega, (hlast hpos).2⟩⟩,
        ?_, hlen⟩
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      by_cases hlt : i + 1 < L.length
      · exact (hpre i hlt).1
      · have heq : i = L.length - 1 := by omega
        subst heq; exact (hlast (by omega)).1
  have hcard_S_of : ∀ minLast r : ℕ, (S_of minLast r).card = ErdosSzekeres33.dpSigs minLast r 33 := by
    intro minLast r
    rw [List.toFinset_card_of_nodup (ErdosSzekeres33.genComps_nodup minLast 6 r 33),
        ErdosSzekeres33.genComps_length_eq_dpSigs]
  have hdisj : ∀ (minLast r1 r2 : ℕ), minLast ≤ 6 → r1 ≠ r2 → Disjoint (S_of minLast r1) (S_of minLast r2) := by
    intro minLast r1 r2 hmin hne
    rw [Finset.disjoint_left]
    intro L h1 h2
    rw [hmem_S_of minLast r1 hmin] at h1
    rw [hmem_S_of minLast r2 hmin] at h2
    exact hne (h1.1.symm.trans h2.1)
  have hS_ge3_eq : S.filter (fun L => allLayersGeThree L) =
      S_of 3 6 ∪ S_of 3 7 ∪ S_of 3 8 ∪ S_of 3 9 ∪ S_of 3 10 ∪ S_of 3 11 := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨hL, h3⟩
      have hlen := hval_len L ((hS_iff L).mp hL)
      have hcases : L.length = 6 ∨ L.length = 7 ∨ L.length = 8 ∨ L.length = 9 ∨
                    L.length = 10 ∨ L.length = 11 := by omega
      have hstep : ∀ r, 6 ≤ r → r ≤ 11 → L.length = r → L ∈ S_of 3 r := by
        intro r hr1 hr2 hr
        rw [← hS_filt_ge3_len r hr1 hr2]
        simp [Finset.mem_filter, hL, h3, hr]
      rcases hcases with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hstep 6 (by omega) (by omega) h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hstep 7 (by omega) (by omega) h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hstep 8 (by omega) (by omega) h))))
      · exact Or.inl (Or.inl (Or.inr (hstep 9 (by omega) (by omega) h)))
      · exact Or.inl (Or.inr (hstep 10 (by omega) (by omega) h))
      · exact Or.inr (hstep 11 (by omega) (by omega) h)
    · rintro (((((h | h) | h) | h) | h) | h)
      · rw [← hS_filt_ge3_len 6 (by omega) (by omega)] at h; simp only [Finset.mem_filter, Bool.and_eq_true] at h; exact ⟨h.1, h.2.1⟩
      · rw [← hS_filt_ge3_len 7 (by omega) (by omega)] at h; simp only [Finset.mem_filter, Bool.and_eq_true] at h; exact ⟨h.1, h.2.1⟩
      · rw [← hS_filt_ge3_len 8 (by omega) (by omega)] at h; simp only [Finset.mem_filter, Bool.and_eq_true] at h; exact ⟨h.1, h.2.1⟩
      · rw [← hS_filt_ge3_len 9 (by omega) (by omega)] at h; simp only [Finset.mem_filter, Bool.and_eq_true] at h; exact ⟨h.1, h.2.1⟩
      · rw [← hS_filt_ge3_len 10 (by omega) (by omega)] at h; simp only [Finset.mem_filter, Bool.and_eq_true] at h; exact ⟨h.1, h.2.1⟩
      · rw [← hS_filt_ge3_len 11 (by omega) (by omega)] at h; simp only [Finset.mem_filter, Bool.and_eq_true] at h; exact ⟨h.1, h.2.1⟩
  have hsum6_card : ∀ (f : ℕ → Finset (List ℕ)),
      (∀ i j, 6 ≤ i → i ≤ 11 → 6 ≤ j → j ≤ 11 → i ≠ j → Disjoint (f i) (f j)) →
      (f 6 ∪ f 7 ∪ f 8 ∪ f 9 ∪ f 10 ∪ f 11).card =
        (f 6).card + (f 7).card + (f 8).card + (f 9).card + (f 10).card + (f 11).card := by
    intro f hd
    have hu : ∀ a b c : Finset (List ℕ), Disjoint a c → Disjoint b c → Disjoint (a ∪ b) c :=
      fun _ _ _ h1 h2 => Finset.disjoint_union_left.mpr ⟨h1, h2⟩
    repeat rw [Finset.card_union_of_disjoint (by
      repeat (first | apply hu | exact hd _ _ (by omega) (by omega) (by omega) (by omega) (by omega)))]
  have hsum6_sum : ∀ (f : ℕ → Finset (List ℕ)) (g : List ℕ → ℕ),
      (∀ i j, 6 ≤ i → i ≤ 11 → 6 ≤ j → j ≤ 11 → i ≠ j → Disjoint (f i) (f j)) →
      (∑ L ∈ f 6 ∪ f 7 ∪ f 8 ∪ f 9 ∪ f 10 ∪ f 11, g L) =
        (∑ L ∈ f 6, g L) + (∑ L ∈ f 7, g L) + (∑ L ∈ f 8, g L) +
        (∑ L ∈ f 9, g L) + (∑ L ∈ f 10, g L) + (∑ L ∈ f 11, g L) := by
    intro f g hd
    have hu : ∀ a b c : Finset (List ℕ), Disjoint a c → Disjoint b c → Disjoint (a ∪ b) c :=
      fun _ _ _ h1 h2 => Finset.disjoint_union_left.mpr ⟨h1, h2⟩
    repeat rw [Finset.sum_union (by
      repeat (first | apply hu | exact hd _ _ (by omega) (by omega) (by omega) (by omega) (by omega)))]
  have hcard_inner6 : ∀ (minLast r : ℕ), minLast ≤ 5 → 2 ≤ r →
      ((S_of minLast r).filter (fun L => hasInnerSixGon L)).card =
        ErdosSzekeres33.countWithInnerSix minLast r 33 := by
    intro minLast r hmin5 hr
    have heq : (S_of minLast r).filter (fun L => hasInnerSixGon L) =
        ((ErdosSzekeres33.genComps minLast 6 r 33).filter ErdosSzekeres33.hasInnerSixGon).toFinset := by
      ext L
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, S_of]
      rfl
    rw [heq, List.toFinset_card_of_nodup ((ErdosSzekeres33.genComps_nodup minLast 6 r 33).filter _),
        ErdosSzekeres33.genComps_withInnerSix_length hmin5 hr]
  have hdum_eq : ∀ (r : ℕ), 2 ≤ r →
      (∑ L ∈ S_of 3 r, dumitruSubcubes L) = ErdosSzekeres33.countSubcubes 5 r 33 := by
    intro r hr
    rw [← ErdosSzekeres33.genComps_subcubes_sum 5 r 33 hr]
    rw [List.sum_toFinset _ (ErdosSzekeres33.genComps_nodup 3 6 r 33)]
    have hmap : ∀ (xs : List (List ℕ)),
        (∀ L ∈ xs, ∀ x ∈ L, 3 ≤ x ∧ x ≤ 6) →
        (xs.map dumitruSubcubes).sum =
        (xs.map (fun L => match L with | [] => 0 | _ :: tl => ErdosSzekeres33.tailWeight 5 tl)).sum := by
      intro xs hxs
      congr 1
      apply List.map_congr_left
      intro L hL
      cases L with
      | nil => rfl
      | cons hd tl =>
        dsimp only [dumitruSubcubes, ErdosSzekeres33.tailWeight]
        have hfold : ∀ (init : ℕ) (ys : List ℕ), (∀ x ∈ ys, 3 ≤ x ∧ x ≤ 6) →
            ys.foldl (fun acc h => acc * (h - 1)) init =
            ys.foldl (fun acc h => acc * (if h == 6 then 5 else h - 1)) init := by
          intro init ys hys
          induction ys generalizing init with
          | nil => rfl
          | cons y ys ihy =>
            have hy := hys y (by simp)
            have hstep : y - 1 = (if y == 6 then 5 else y - 1) := by
              by_cases h6 : y = 6 <;> simp [h6]
            rw [List.foldl_cons, List.foldl_cons, ← hstep]
            exact ihy _ (fun x hx => hys x (by simp [hx]))
        exact hfold 1 tl (fun x hx => hxs (hd :: tl) hL x (by simp [hx]))
    exact hmap _ (fun L hL x hx => by
      have hval := (ErdosSzekeres33.mem_genComps_iff (by omega) (by omega)).mp hL
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      by_cases hlt : i + 1 < L.length
      · exact hval.2.2.2.1 i hlt
      · have heq : i = L.length - 1 := by omega
        subst heq; exact hval.2.2.2.2 (by omega))
  have hsurv_eq : ∀ (r : ℕ), 2 ≤ r →
      (∑ L ∈ S_of 3 r, survivingSubcubes L) = ErdosSzekeres33.countSubcubes 4 r 33 := by
    intro r hr
    rw [← ErdosSzekeres33.genComps_subcubes_sum 4 r 33 hr]
    rw [List.sum_toFinset _ (ErdosSzekeres33.genComps_nodup 3 6 r 33)]
    induction ErdosSzekeres33.genComps 3 6 r 33 with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rfl
  have hsurv_le : ∀ L : List ℕ, survivingSubcubes L ≤ dumitruSubcubes L := by
    intro L
    cases L with
    | nil => exact le_rfl
    | cons _ tl =>
      dsimp only [survivingSubcubes, dumitruSubcubes]
      have hfold : ∀ (a b : ℕ) (ys : List ℕ), a ≤ b →
          ys.foldl (fun acc h => acc * (if h == 6 then 4 else h - 1)) a ≤
          ys.foldl (fun acc h => acc * (h - 1)) b := by
        intro a b ys hab
        induction ys generalizing a b with
        | nil => exact hab
        | cons y ys ihy =>
          simp only [List.foldl_cons]
          apply ihy
          have hstep : (if y == 6 then 4 else y - 1) ≤ y - 1 := by
            by_cases h6 : y = 6 <;> simp [h6]
          exact Nat.mul_le_mul hab hstep
      exact hfold 1 1 tl le_rfl
  have hdiff_eq : ∀ (r : ℕ), 2 ≤ r →
      (∑ L ∈ S_of 3 r, (dumitruSubcubes L - survivingSubcubes L)) =
        ErdosSzekeres33.countSubcubes 5 r 33 - ErdosSzekeres33.countSubcubes 4 r 33 := by
    intro r hr
    rw [← hdum_eq r hr, ← hsurv_eq r hr]
    have hadd : (∑ L ∈ S_of 3 r, (dumitruSubcubes L - survivingSubcubes L)) +
        (∑ L ∈ S_of 3 r, survivingSubcubes L) = ∑ L ∈ S_of 3 r, dumitruSubcubes L := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro L _
      exact Nat.sub_add_cancel (hsurv_le L)
    omega
  have hc := ErdosSzekeres33.thm1_1_census_33
  refine ⟨S, hS_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hS_filt_len 6 (by omega) (by omega), hS_filt_len 7 (by omega) (by omega),
      hS_filt_len 8 (by omega) (by omega), hS_filt_len 9 (by omega) (by omega),
      hS_filt_len 10 (by omega) (by omega), hS_filt_len 11 (by omega) (by omega),
      hcard_S_of]
    exact hc.1
  · rw [hsum6_card (S_of 1) (fun i j _ _ _ _ hne => hdisj 1 i j (by omega) hne)]
    simp only [hcard_S_of]
    exact hc.2.1
  · simp only [hS_filt_ge3_len 6 (by omega) (by omega), hS_filt_ge3_len 7 (by omega) (by omega),
      hS_filt_ge3_len 8 (by omega) (by omega), hS_filt_ge3_len 9 (by omega) (by omega),
      hS_filt_ge3_len 10 (by omega) (by omega), hS_filt_ge3_len 11 (by omega) (by omega),
      hcard_S_of]
    exact hc.2.2.1
  · rw [hS_ge3_eq, hsum6_card (S_of 3) (fun i j _ _ _ _ hne => hdisj 3 i j (by omega) hne)]
    simp only [hcard_S_of]
    exact hc.2.2.2.1
  · have hfilt : S.filter (fun L => allLayersGeThree L && hasInnerSixGon L) =
        (S.filter (fun L => allLayersGeThree L)).filter (fun L => hasInnerSixGon L) := by
      ext L; simp [Finset.mem_filter, Bool.and_eq_true, and_assoc]
    rw [hfilt, hS_ge3_eq]
    simp only [Finset.filter_union]
    rw [hsum6_card (fun r => (S_of 3 r).filter (fun L => hasInnerSixGon L))
      (fun i j _ _ _ _ hne => (hdisj 3 i j (by omega) hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    simp only [hcard_inner6 3 6 (by omega) (by omega), hcard_inner6 3 7 (by omega) (by omega),
      hcard_inner6 3 8 (by omega) (by omega), hcard_inner6 3 9 (by omega) (by omega),
      hcard_inner6 3 10 (by omega) (by omega), hcard_inner6 3 11 (by omega) (by omega)]
    exact hc.2.2.2.2.1
  · simp only [S, Finset.filter_union]
    rw [hsum6_card (fun r => (S_of 1 r).filter (fun L => hasInnerSixGon L))
      (fun i j _ _ _ _ hne => (hdisj 1 i j (by omega) hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    simp only [hcard_inner6 1 6 (by omega) (by omega), hcard_inner6 1 7 (by omega) (by omega),
      hcard_inner6 1 8 (by omega) (by omega), hcard_inner6 1 9 (by omega) (by omega),
      hcard_inner6 1 10 (by omega) (by omega), hcard_inner6 1 11 (by omega) (by omega)]
    exact hc.2.2.2.2.2.1
  · rw [hS_ge3_eq, hsum6_sum (S_of 3) dumitruSubcubes (fun i j _ _ _ _ hne => hdisj 3 i j (by omega) hne)]
    simp only [hdum_eq 6 (by omega), hdum_eq 7 (by omega), hdum_eq 8 (by omega),
      hdum_eq 9 (by omega), hdum_eq 10 (by omega), hdum_eq 11 (by omega)]
    exact hc.2.2.2.2.2.2.1
  · rw [hS_ge3_eq, hsum6_sum (S_of 3) (fun L => dumitruSubcubes L - survivingSubcubes L)
      (fun i j _ _ _ _ hne => hdisj 3 i j (by omega) hne)]
    simp only [hdiff_eq 6 (by omega), hdiff_eq 7 (by omega), hdiff_eq 8 (by omega),
      hdiff_eq 9 (by omega), hdiff_eq 10 (by omega), hdiff_eq 11 (by omega)]
    exact hc.2.2.2.2.2.2.2

theorem thm1_2_supporting_chord {P : Finset (ℝ × ℝ)} {k : ℕ} {u v : ℝ × ℝ}
    (hk : 4 ≤ k) (hgp : NoThreeCollinear P) (hnok : NoConvexKGon P k)
    (hu : u ∈ P \ outerLayer P) (hv : v ∈ P \ outerLayer P) (huv : u ≠ v) :
    let A := outerLayer P
    let Apos := A.filter (fun x => 0 < orient2d u v x)
    let Aneg := A.filter (fun x => orient2d u v x < 0)
    Apos.card + Aneg.card = A.card ∧
    1 ≤ Apos.card ∧ Apos.card ≤ k - 3 ∧
    1 ≤ Aneg.card ∧ Aneg.card ≤ k - 3 :=
  ErdosSzekeres33.thm1_2_supporting_chord hk hgp hnok hu hv huv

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
    AW.card + c ≤ k - 1 :=
  ErdosSzekeres33.thm1_2_far_chain_visibility hk hm hw1 hw2 hgp hnok b hb_inj hb_in hb_ccw

theorem cor1_3_w5_ax5_forces_7gon (χ : SignMap 7)
    (hχ : IsAlternating χ)
    (hax5 : SatisfiesAX5Full χ)
    (hfix : SatisfiesDumitruW5Fixed χ) :
    (∀ x y : Fin 7, 2 ≤ x.val → x < y → y.val ≤ 5 → χ 0 x y = true) ∧
    IsConvexKGonChirotope χ Finset.univ 7 :=
  ErdosSzekeres33.cor1_3_w5_ax5_forces_7gon χ hχ hax5 hfix

theorem cor1_3_64_completions :
    countW5 SatisfiesGeo4 = 40 ∧
    countW5 (fun χ => SatisfiesGeo4 χ ∧ ¬ IsConvexKGonChirotope χ Finset.univ 7) = 39 ∧
    countW5 (fun χ => SatisfiesGeo4 χ ∧ SatisfiesAX5Full χ) = 1 ∧
    countW5 (fun χ => SatisfiesGeo4 χ ∧ SatisfiesAX5Full χ ∧
      ¬ IsConvexKGonChirotope χ Finset.univ 7) = 0 ∧
    (∃ a s t t' : ℝ × ℝ,
      0 < orient2d a s t ∧ 0 < orient2d s t t' ∧
      orient2d t t' a < 0 ∧ 0 < orient2d t' a s) := by
  have hc := ErdosSzekeres33.cor1_3_64_completions
  have halt : ∀ m : Fin 64, IsAlternating (w5Completion m) :=
    fun _ => ErdosSzekeres33.altOfOrdered_isAlternating _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold countW5
    rw [finset_card_filter_finRange _ (fun m => ErdosSzekeres33.checkGeo4 7 (w5Completion m))
      (fun m => checkGeo4_iff (w5Completion m))]
    exact hc.1
  · unfold countW5
    rw [finset_card_filter_finRange _
      (fun m => ErdosSzekeres33.checkGeo4 7 (w5Completion m) &&
        !ErdosSzekeres33.checkAllQuadsConvex 7 (w5Completion m))
      (fun m => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          checkGeo4_iff, checkAllQuadsConvex7_iff])]
    exact hc.2.1
  · unfold countW5
    rw [finset_card_filter_finRange _
      (fun m => ErdosSzekeres33.checkGeo4 7 (w5Completion m) &&
        ErdosSzekeres33.checkAX5Reduced 7 (w5Completion m))
      (fun m => by
        simp only [Bool.and_eq_true, checkGeo4_iff, checkAX5Reduced_iff _ (halt m)])]
    exact hc.2.2.1
  · unfold countW5
    rw [finset_card_filter_finRange _
      (fun m => ErdosSzekeres33.checkGeo4 7 (w5Completion m) &&
        ErdosSzekeres33.checkAX5Reduced 7 (w5Completion m) &&
        !ErdosSzekeres33.checkAllQuadsConvex 7 (w5Completion m))
      (fun m => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          checkGeo4_iff, checkAX5Reduced_iff _ (halt m), checkAllQuadsConvex7_iff, and_assoc])]
    exact hc.2.2.2
  · exact ⟨(0, 0), (10, 0), (5, 5), (2, 1), ErdosSzekeres33.cor1_3_geo4_z2_quad⟩

theorem thm1_4_strong_valtr_clusters {m : ℕ} (A : Fin m → Finset (ℝ × ℝ))
    (hdisj : Pairwise (fun s t => Disjoint (A s) (A t)))
    (hne : ∀ t : Fin m, (A t).Nonempty)
    (hno7 : NoConvexKGon (Finset.univ.biUnion A) 7)
    (hframe : ∀ t : Fin m, 2 ≤ (A t).card →
      ValtrClusterInFrame (A t) ((Finset.univ.erase t).biUnion A))
    (hglue : ∀ (C : Fin m → List (ℝ × ℝ)),
      (∀ t : Fin m, (C t).length ≥ 1 ∧ IsOutwardChain (A t) (C t)) →
      (∑ t : Fin m, (C t).length) ≤ 6) :
    (4 ≤ m → (∀ t : Fin m, 2 ≤ (A t).card) → False) ∧
    (m = 3 → (∀ t : Fin m, 2 ≤ (A t).card) → (Finset.univ.biUnion A).card ≤ 18) ∧
    (m = 3 → (∃ t0 : Fin m, (A t0).card = 1 ∧ ∀ t : Fin m, t ≠ t0 → 2 ≤ (A t).card) →
      (Finset.univ.biUnion A).card ≤ 28) :=
  ErdosSzekeres33.thm1_4_strong_valtr_clusters A hdisj hne hno7 hframe hglue

theorem thm2_1_reduced_ax5_equiv_full {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ) :
    SatisfiesAX5Reduced χ ↔ SatisfiesAX5Full χ :=
  ErdosSzekeres33.thm2_1_reduced_ax5_equiv_full χ hχ

theorem thm2_1_clause_set_and_count (n : ℕ) :
    reducedAX5Clauses n = fullAX5Clauses n ∧
    (reducedAX5Clauses n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3 :=
  ⟨ErdosSzekeres33.thm2_1_clause_set_eq n, (ErdosSzekeres33.thm2_1_clause_card_formula n).1⟩

theorem thm2_2_axiom_hierarchy_n5 :
    countMasks5 SatisfiesGeo4 = 544 ∧
    countMasks5 SatisfiesAX5Full = 384 ∧
    countMasks5 IsCCSystem = 264 ∧
    countMasks5 IsRank3Signotope = 62 ∧
    countMasks5 (fun χ => NoConvexKGonChirotope χ 4) = 80 ∧
    countMasks5 (fun χ => SatisfiesGeo4 χ ∧ NoConvexKGonChirotope χ 4) = 0 ∧
    countMasks5 (fun χ => SatisfiesAX5Full χ ∧ NoConvexKGonChirotope χ 4) = 0 := by
  have hc := ErdosSzekeres33.thm2_2_axiom_hierarchy_n5
  have halt : ∀ m : Fin 1024, IsAlternating (signMap5OfMask m) :=
    fun _ => ErdosSzekeres33.altOfOrdered_isAlternating _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold countMasks5
    rw [finset_card_filter_finRange _ (fun m => ErdosSzekeres33.checkGeo4 5 (signMap5OfMask m))
      (fun m => checkGeo4_iff (signMap5OfMask m))]
    exact hc.1
  · unfold countMasks5
    rw [finset_card_filter_finRange _ (fun m => ErdosSzekeres33.checkAX5Reduced 5 (signMap5OfMask m))
      (fun m => checkAX5Reduced_iff (signMap5OfMask m) (halt m))]
    exact hc.2.1
  · unfold countMasks5
    rw [finset_card_filter_finRange _
      (fun m => ErdosSzekeres33.checkGeo4 5 (signMap5OfMask m) &&
        ErdosSzekeres33.checkAX5Reduced 5 (signMap5OfMask m))
      (fun m => by
        simp only [Bool.and_eq_true, checkGeo4_iff, checkAX5Reduced_iff _ (halt m),
          IsCCSystem, halt m, true_and])]
    exact hc.2.2.1
  · unfold countMasks5
    rw [finset_card_filter_finRange _ (fun m => ErdosSzekeres33.checkSignotope5 (signMap5OfMask m))
      (fun m => checkSignotope5_iff (signMap5OfMask m) (halt m))]
    exact hc.2.2.2.1
  · unfold countMasks5
    rw [finset_card_filter_finRange _ (fun m => ErdosSzekeres33.checkNoConvex4On5 (signMap5OfMask m))
      (fun m => checkNoConvex4On5_iff (signMap5OfMask m))]
    exact hc.2.2.2.2.1
  · unfold countMasks5
    rw [finset_card_filter_finRange _
      (fun m => ErdosSzekeres33.checkGeo4 5 (signMap5OfMask m) &&
        ErdosSzekeres33.checkNoConvex4On5 (signMap5OfMask m))
      (fun m => by
        simp only [Bool.and_eq_true, checkGeo4_iff, checkNoConvex4On5_iff])]
    exact hc.2.2.2.2.2.1
  · unfold countMasks5
    rw [finset_card_filter_finRange _
      (fun m => ErdosSzekeres33.checkAX5Reduced 5 (signMap5OfMask m) &&
        ErdosSzekeres33.checkNoConvex4On5 (signMap5OfMask m))
      (fun m => by
        simp only [Bool.and_eq_true, checkAX5Reduced_iff _ (halt m), checkNoConvex4On5_iff])]
    exact hc.2.2.2.2.2.2

theorem prop16_signMap6OfMask_bijective :
    (∀ m : Fin 1048576, IsAlternating (signMap6OfMask m)) ∧
    (∀ χ : SignMap 6, IsAlternating χ → ∃! m : Fin 1048576, ∀ a b c : Fin 6,
      PairwiseDistinct3 a b c → signMap6OfMask m a b c = χ a b c) :=
  ErdosSzekeres33.prop16_signMap6OfMask_bijective

theorem prop16_n6_axiom_census :
    countMasks6 SatisfiesGeo4 = 173128 ∧
    countMasks6 SatisfiesAX5Full = 23808 ∧
    countMasks6 IsCCSystem = 11904 ∧
    countMasks6 IsRank3Signotope = 908 :=
  ErdosSzekeres33.prop16_n6_axiom_census

theorem thm2_2_es_geo4_4_le_5 (χ : SignMap 5) (hχ : IsAlternating χ)
    (hg4 : SatisfiesGeo4 χ) : ¬ NoConvexKGonChirotope χ 4 :=
  ErdosSzekeres33.thm2_2_es_geo4_4_le_5 χ hχ hg4

theorem thm2_2_es_ax5_4_le_5 (χ : SignMap 5) (hχ : IsAlternating χ)
    (hax5 : SatisfiesAX5Full χ) : ¬ NoConvexKGonChirotope χ 4 :=
  ErdosSzekeres33.thm2_2_es_ax5_4_le_5 χ hχ hax5

theorem thm2_2_es_tier0_4_exact :
    (∃ χ : SignMap 8, IsAlternating χ ∧ NoConvexKGonChirotope χ 4) ∧
    (∀ χ : SignMap 9, IsAlternating χ → ¬ NoConvexKGonChirotope χ 4) :=
  ⟨⟨ErdosSzekeres33.tier0Witness8, ErdosSzekeres33.thm2_2_es_tier0_4_lower⟩,
   ErdosSzekeres33.thm2_2_es_tier0_4_upper⟩

theorem thm2_3_es_geo4_5_ge_11 :
    (∃ χ : SignMap 9, IsAlternating χ ∧ SatisfiesGeo4 χ ∧
      NoConvexKGonChirotope χ 5 ∧ countConvex4Subsets χ = 50) ∧
    (∃ χ : SignMap 10, IsAlternating χ ∧ SatisfiesGeo4 χ ∧
      NoConvexKGonChirotope χ 5 ∧ countConvex4Subsets χ = 82) := by
  have h := ErdosSzekeres33.thm2_3_es_geo4_5_ge_11
  refine ⟨⟨ErdosSzekeres33.geo4Witness9, h.1, h.2.1, h.2.2.1, ?_⟩,
          ⟨ErdosSzekeres33.geo4Witness10, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩⟩
  · rw [countConvex4Subsets_eq]; exact h.2.2.2.1
  · rw [countConvex4Subsets_eq]; exact h.2.2.2.2.2.2.2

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
      NoConvexKGon P 7) := by
  have h1 := ErdosSzekeres33.prong3_cup_cap_walls
  have h2 := ErdosSzekeres33.prong3_etv_bounds
  exact ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

end ErdosSzekeres33Challenge
