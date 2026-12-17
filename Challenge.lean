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

/-!
# Palomar Challenge: Structural Pruning, Reduced-AX5 Equivalence, and Axiom Separations for the Erdős–Szekeres Heptagon Problem

Self-contained definitions of planar general position (`NoThreeCollinear`), strict convex
position (`InConvexPosition`, `NoConvexKGon`), convex-layer peeling (`outerLayer`,
`convexLayerSizes`), valid convex-layer compositions (`ValidLayerSignature`,
`hasInnerSixGon`, `allLayersGeThree`, `dumitruSubcubes`, `survivingSubcubes`), `x`-monotone
cups and caps (`XDistinct`, `IsCup`, `IsCap`, `NoCup`, `NoCap`), central projection and
Valtr cluster frames (`centralProj`, `IsOutwardChain`, `ValtrClusterInFrame`), and
combinatorial chirotopes and orientation axioms (`SignMap`, `IsAlternating`,
`SatisfiesGeo4`, `SatisfiesAX5Full`, `SatisfiesAX5Reduced`, `IsCCSystem`,
`IsRank3Signotope`, `IsConvexKGonChirotope`, `NoConvexKGonChirotope`, `fullAX5Clauses`,
`reducedAX5Clauses`, `SatisfiesDumitruW5Fixed`), together with all 17 compared theorems.

Scope, stated plainly:
* All 17 compared statements are unconditional (zero external hypotheses).
* The Erdős–Szekeres heptagon conjecture `ES(7) = 33` itself remains open.
* This file contains the 17 expected Palomar challenge statement `sorry` placeholders;
  `Solution.lean` and the `ErdosSzekeres33` library contain zero `sorry`, zero
  `native_decide`, and standard axioms only.
-/

@[expose] public section

namespace ErdosSzekeres33Challenge

/-! ### 1. Planar Geometry on `ℝ × ℝ` -/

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

/-! ### 4. The 17 Palomar-Compared Theorems -/

/-- **Theorem 1.1 (Part 1 — Convex-Layer Count and Size Bounds at `n = 33, k = 7`):**
Every `33`-point general-position `7`-gon-free planar set `P ⊂ ℝ²` has between `6` and `11`
convex layers satisfying `ValidLayerSignature 33 7 (convexLayerSizes P)`. -/
theorem thm1_1_layer_bounds {P : Finset (ℝ × ℝ)}
    (hcard : P.card = 33) (hgp : NoThreeCollinear P) (hno7 : NoConvexKGon P 7) :
    ValidLayerSignature 33 7 (convexLayerSizes P) ∧
    6 ≤ (convexLayerSizes P).length ∧ (convexLayerSizes P).length ≤ 11 := by
  sorry

/-- **Theorem 1.1 (Part 2 — Exact Semantic Census of `33`-Point `7`-Gon-Free Layer Compositions):**
The finite set `S` of all compositions satisfying `ValidLayerSignature 33 7` has exact size
`22,765` (`(56, 2254, 9584, 8893, 1912, 66)` across `r = 6..11`), `10,121` templates with
all layers `≥ 3` (`(56, 1918, 5328, 2598, 220, 1)`), `6,792` (`h_r ≥ 3`) and `15,026` (all)
containing an inner `6`-gon, `20,342,705` non-zero anchored sub-cubes, and `3,748,896`
sub-cubes eliminated at `w_i = 5`. -/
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
  sorry

/-- **Theorem 1.2 (Part 1 — Supporting-Chord Partition Bound in `ℝ²`):**
For any `k ≥ 4`, general-position `k`-gon-free `P ⊂ ℝ²`, and distinct interior points
`u, v ∈ P \ outerLayer P`, the line `ℓ(u, v)` partitions `A = outerLayer P` into `A⁺` and
`A⁻` with `1 ≤ |A⁺| ≤ k - 3` and `1 ≤ |A⁻| ≤ k - 3`. -/
theorem thm1_2_supporting_chord {P : Finset (ℝ × ℝ)} {k : ℕ} {u v : ℝ × ℝ}
    (hk : 4 ≤ k) (hgp : NoThreeCollinear P) (hnok : NoConvexKGon P k)
    (hu : u ∈ P \ outerLayer P) (hv : v ∈ P \ outerLayer P) (huv : u ≠ v) :
    let A := outerLayer P
    let Apos := A.filter (fun x => 0 < orient2d u v x)
    let Aneg := A.filter (fun x => orient2d u v x < 0)
    Apos.card + Aneg.card = A.card ∧
    1 ≤ Apos.card ∧ Apos.card ≤ k - 3 ∧
    1 ≤ Aneg.card ∧ Aneg.card ≤ k - 3 := by
  sorry

/-- **Theorem 1.2 (Part 2 — Far-Chain Arc-Containment Visibility Bound in `ℝ²`):**
For a CCW strictly convex `m`-gon `b ⊂ P \ outerLayer P` inside a general-position
`k`-gon-free planar set `P` and a contiguous arc of `w` edges (`c = m + 1 - w`), the set
`AW` of outer-layer points seeing only edges inside that arc satisfies `|AW| + c ≤ k - 1`. -/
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
  sorry

/-- **Corollary 1.3 (Part 1 — Algebraic `AX5` Elimination of `w_i = 5`):**
Any alternating triple system on `7` points satisfying full Knuth `AX5` and the `29` fixed
`w_i = 5` unit clauses forces all `6` free triples positive and makes `Finset.univ` a convex
`7`-gon. -/
theorem cor1_3_w5_ax5_forces_7gon (χ : SignMap 7)
    (hχ : IsAlternating χ)
    (hax5 : SatisfiesAX5Full χ)
    (hfix : SatisfiesDumitruW5Fixed χ) :
    (∀ x y : Fin 7, 2 ≤ x.val → x < y → y.val ≤ 5 → χ 0 x y = true) ∧
    IsConvexKGonChirotope χ Finset.univ 7 := by
  sorry

/-- **Corollary 1.3 (Part 2 — Exhaustive `2^6 = 64` `w_i = 5` Completion Audit & `ℤ²` Contrast):**
Across all `64` completions of the `6` free triples at `w_i = 5`, `40` satisfy `geo4` and
`39` of those avoid a convex `7`-gon, whereas adding `AX5` leaves `1` valid CC-system and
`0` `7`-gon-free models; moreover the cyclic `++-+` 4-tuple is realizable in `ℝ²`. -/
theorem cor1_3_64_completions :
    countW5 SatisfiesGeo4 = 40 ∧
    countW5 (fun χ => SatisfiesGeo4 χ ∧ ¬ IsConvexKGonChirotope χ Finset.univ 7) = 39 ∧
    countW5 (fun χ => SatisfiesGeo4 χ ∧ SatisfiesAX5Full χ) = 1 ∧
    countW5 (fun χ => SatisfiesGeo4 χ ∧ SatisfiesAX5Full χ ∧
      ¬ IsConvexKGonChirotope χ Finset.univ 7) = 0 ∧
    (∃ a s t t' : ℝ × ℝ,
      0 < orient2d a s t ∧ 0 < orient2d s t t' ∧
      orient2d t t' a < 0 ∧ 0 < orient2d t' a s) := by
  sorry

/-- **Theorem 1.4 (Strong Valtr Mutually-Avoiding Cluster Elimination in `ℝ²`):**
Any `7`-gon-free decomposition into `m` mutually-avoiding Valtr clusters satisfying the
outward-chain gluing law `∑ |C_t| ≤ 6` cannot have `m ≥ 4` clusters of size `≥ 2`, has at
most `18` points when `m = 3` with all clusters `≥ 2`, and has at most `28` points when
`m = 3` with one singleton and two clusters of size `≥ 2` (all strictly below `33`). -/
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
      (Finset.univ.biUnion A).card ≤ 28) := by
  sorry

/-- **Theorem 2.1 (Part 1 — Universal Logical Equivalence of Reduced and Full `AX5`):**
For every `n : ℕ` and every alternating `χ : SignMap n`, the reduced `p3 < p4 ∧ p3 < p5`
`AX5` condition is logically equivalent to full `P(n, 5)` Knuth `AX5`. -/
theorem thm2_1_reduced_ax5_equiv_full {n : ℕ} (χ : SignMap n) (hχ : IsAlternating χ) :
    SatisfiesAX5Reduced χ ↔ SatisfiesAX5Full χ := by
  sorry

/-- **Theorem 2.1 (Part 2 — Exact Normalized SAT Clause-Set Identity and Universal Count):**
For every `n : ℕ`, `reducedAX5Clauses n = fullAX5Clauses n`, and both have exact cardinality
`n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3` (giving `40` at `n = 5` and `240` at `n = 6`). -/
theorem thm2_1_clause_set_and_count (n : ℕ) :
    reducedAX5Clauses n = fullAX5Clauses n ∧
    (reducedAX5Clauses n).card = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 3 := by
  sorry

/-- **Theorem 2.2 (Part 1 — Exact `n = 5` Axiom Hierarchy Census across `2^10 = 1,024` Systems):**
Among all `1,024` alternating triple systems on `Fin 5`: `544` satisfy `geo4`, `384` satisfy
`AX5`, `264` are Knuth CC-systems, `62` are rank-3 signotopes, `80` avoid convex `4`-gons in
Tier 0, and `0` avoid convex `4`-gons under either `geo4` alone or `AX5` alone. -/
theorem thm2_2_axiom_hierarchy_n5 :
    countMasks5 SatisfiesGeo4 = 544 ∧
    countMasks5 SatisfiesAX5Full = 384 ∧
    countMasks5 IsCCSystem = 264 ∧
    countMasks5 IsRank3Signotope = 62 ∧
    countMasks5 (fun χ => NoConvexKGonChirotope χ 4) = 80 ∧
    countMasks5 (fun χ => SatisfiesGeo4 χ ∧ NoConvexKGonChirotope χ 4) = 0 ∧
    countMasks5 (fun χ => SatisfiesAX5Full χ ∧ NoConvexKGonChirotope χ 4) = 0 := by
  sorry

/-- **Proposition 16 (Part 1a — `signMap6OfMask` Enumerates the Alternating Triple Systems on `Fin 6`):**
Every `signMap6OfMask m` is alternating, and every alternating `χ : SignMap 6` agrees on all
pairwise-distinct triples with `signMap6OfMask m` for exactly one `m : Fin 1048576`. -/
theorem prop16_signMap6OfMask_bijective :
    (∀ m : Fin 1048576, IsAlternating (signMap6OfMask m)) ∧
    (∀ χ : SignMap 6, IsAlternating χ → ∃! m : Fin 1048576, ∀ a b c : Fin 6,
      PairwiseDistinct3 a b c → signMap6OfMask m a b c = χ a b c) := by
  sorry

/-- **Proposition 16 (Part 1b — Exact `n = 6` Axiom Census across `2^20 = 1,048,576` Systems):**
Among all `1,048,576` alternating triple systems on `Fin 6`: `173,128` satisfy `geo4`,
`23,808` satisfy `AX5`, `11,904` are Knuth CC-systems, and `908` are rank-3 signotopes. -/
theorem prop16_n6_axiom_census :
    countMasks6 SatisfiesGeo4 = 173128 ∧
    countMasks6 SatisfiesAX5Full = 23808 ∧
    countMasks6 IsCCSystem = 11904 ∧
    countMasks6 IsRank3Signotope = 908 := by
  sorry

/-- **Theorem 2.2 (Part 2a — Semantic `geo4` Threshold `ES_{geo4}(4) ≤ 5`):**
Every alternating `geo4` triple system on `5` points contains a convex `4`-gon. -/
theorem thm2_2_es_geo4_4_le_5 (χ : SignMap 5) (hχ : IsAlternating χ)
    (hg4 : SatisfiesGeo4 χ) : ¬ NoConvexKGonChirotope χ 4 := by
  sorry

/-- **Theorem 2.2 (Part 2b — Semantic `AX5` Threshold `ES_{AX5}(4) ≤ 5`):**
Every alternating `AX5` triple system on `5` points contains a convex `4`-gon. -/
theorem thm2_2_es_ax5_4_le_5 (χ : SignMap 5) (hχ : IsAlternating χ)
    (hax5 : SatisfiesAX5Full χ) : ¬ NoConvexKGonChirotope χ 4 := by
  sorry

/-- **Theorem 2.2 (Part 3 — Exact Tier-0 Threshold `ES_T(4) = 9`):**
There exists an `8`-point alternating triple system avoiding all convex `4`-gons, and no
`9`-point alternating triple system avoids convex `4`-gons. -/
theorem thm2_2_es_tier0_4_exact :
    (∃ χ : SignMap 8, IsAlternating χ ∧ NoConvexKGonChirotope χ 4) ∧
    (∀ χ : SignMap 9, IsAlternating χ → ¬ NoConvexKGonChirotope χ 4) := by
  sorry

/-- **Theorem 2.3 (Explicit `geo4`-Only Separation `ES_{geo4}(5) ≥ 11 > 9`):**
There exist `9`-point (`50` convex `4`-subsets) and `10`-point (`82` convex `4`-subsets)
alternating `geo4`-valid triple systems containing no convex `5`-gon. -/
theorem thm2_3_es_geo4_5_ge_11 :
    (∃ χ : SignMap 9, IsAlternating χ ∧ SatisfiesGeo4 χ ∧
      NoConvexKGonChirotope χ 5 ∧ countConvex4Subsets χ = 50) ∧
    (∃ χ : SignMap 10, IsAlternating χ ∧ SatisfiesGeo4 χ ∧
      NoConvexKGonChirotope χ 5 ∧ countConvex4Subsets χ = 82) := by
  sorry

/-- **Prong 3 (Planar Cup-Cap Walls and Erdős–Tuza–Valtr / Erdős–Szekeres Lower Bounds):**
Explicit `x`-distinct general-position finite subsets of `ℝ²` realize the pure monotone
cup-cap walls (`33, 34, 35` points avoiding `6`-cups and `5`-caps; `126` points avoiding
`7`-cups and `6`-caps) and certify `N(7, 5, 6) ≥ 25`, `N(7, 6, 7) ≥ 31`, `ES(6) ≥ 17`,
and `ES(7) ≥ 33`. -/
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
  sorry

end ErdosSzekeres33Challenge
