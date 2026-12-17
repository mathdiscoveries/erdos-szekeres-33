module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for `ErdosSzekeres33`

Self-contained planar geometry (`ℝ × ℝ`) and combinatorial chirotope / orientation-axiom
definitions for the Erdős–Szekeres convex heptagon structural pruning, axiom-hierarchy,
and monotone cup-cap obstruction theorems:

1. **Planar Geometry (`ℝ × ℝ`):**
   - `orient2d p q r`: signed doubled area `(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)`.
   - `NoThreeCollinear P`: general position on finite planar point sets.
   - `InConvexPosition S` / `NoConvexKGon P k`: strict convex position via `convexHull ℝ`.
   - `outerLayer P` and `convexLayerSizes P`: convex-layer peeling.
   - `IsCup L`, `IsCap L`, `NoCup P a`, `NoCap P b`: `x`-monotone cups and caps.
2. **Convex-Layer Signature Universe:**
   - `ValidLayerSignature totalN forbidK L`: compositions `(h₁, …, hᵣ)` summing to `totalN`
     with `3 ≤ hᵢ ≤ forbidK - 1` for `i < r` and `1 ≤ hᵣ ≤ forbidK - 1`.
3. **Combinatorial Chirotopes & Orientation Axiom Hierarchy:**
   - `SignMap n := Fin n → Fin n → Fin n → Bool`, `IsAlternating χ`.
   - `cyc4Pattern`, `IsForbiddenCyc4` (`+-+-`, `-+-+`), `IsConvexCyc4`.
   - `SatisfiesGeo4`, `SatisfiesAX5Full`, `SatisfiesAX5Reduced`, `IsCCSystem`,
     `IsRank3Signotope`, `IsConvexKGonChirotope`, `NoConvexKGonChirotope`.
-/

@[expose] public section

namespace ErdosSzekeres33

/-! ### 1. Planar Geometry on `ℝ × ℝ` -/

/-- Exact signed doubled area `det(q - p, r - p)` of three points in `ℝ²`. -/
def orient2d (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- General position: no three pairwise distinct points of `P` are collinear. -/
def NoThreeCollinear (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → orient2d p q r ≠ 0

/-- A finite planar point set `S` is in strictly convex position iff no point of `S`
lies in the convex hull of the remaining points of `S`. -/
def InConvexPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

/-- `P` contains no `k`-element subset in strictly convex position. -/
def NoConvexKGon (P : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∀ S : Finset (ℝ × ℝ), S ⊆ P → S.card = k → ¬ InConvexPosition S

/-- The outer convex layer (set of extreme points) of a finite planar point set `P`. -/
noncomputable def outerLayer (P : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  open Classical in
  P.filter (fun x => x ∉ convexHull ℝ ((P.erase x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))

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

/-! ### 2. Convex-Layer Signature Compositions -/

/-- A list `L = [h₁, …, hᵣ]` is a valid convex-layer composition for `totalN` points
forbidding convex `forbidK`-gons iff `L` is nonempty, sums to `totalN`, every non-final
layer satisfies `3 ≤ hᵢ ≤ forbidK - 1`, and the final layer satisfies `1 ≤ hᵣ ≤ forbidK - 1`. -/
def ValidLayerSignature (totalN forbidK : ℕ) (L : List ℕ) : Prop :=
  L ≠ [] ∧
  L.sum = totalN ∧
  (∀ i : ℕ, (h : i + 1 < L.length) →
    3 ≤ L[i]'(Nat.lt_of_succ_lt h) ∧ L[i]'(Nat.lt_of_succ_lt h) ≤ forbidK - 1) ∧
  (∀ h : L.length > 0,
    1 ≤ L[L.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) ∧
    L[L.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) ≤ forbidK - 1)

/-- Whether a composition has an inner `6`-gon layer (`hᵢ = 6` for some `i ≥ 1`, 0-indexed). -/
def hasInnerSixGon (L : List ℕ) : Bool :=
  match L with
  | [] => false
  | _ :: rest => rest.any (· == 6)

/-- Whether all layers of a composition have size `≥ 3` (Dumitru's `H = 33` template domain). -/
def allLayersGeThree (L : List ℕ) : Bool :=
  L.all (· ≥ 3)

/-- Number of Dumitru non-zero offset sub-cubes `∏_{i ≥ 1} (hᵢ - 1)` for a template. -/
def dumitruSubcubes (L : List ℕ) : ℕ :=
  match L with
  | [] => 0
  | _ :: rest => rest.foldl (fun acc h => acc * (h - 1)) 1

/-- Number of sub-cubes surviving `wᵢ ≠ 5` elimination on inner `6`-gons:
`∏_{i ≥ 1} (if hᵢ = 6 then 4 else hᵢ - 1)`. -/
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

/-- Alternating antisymmetry on pairwise distinct triples (Tier 0: Alternating Triple Systems). -/
def IsAlternating {n : ℕ} (χ : SignMap n) : Prop :=
  (∀ a b c : Fin n, PairwiseDistinct3 a b c → χ b c a = χ a b c) ∧
  (∀ a b c : Fin n, PairwiseDistinct3 a b c → χ a c b = !χ a b c)

/-- Cyclic 4-tuple orientation pattern `(χ(a,b,c), χ(b,c,d), χ(c,d,a), χ(d,a,b))`. -/
def cyc4Pattern {n : ℕ} (χ : SignMap n) (a b c d : Fin n) : Bool × Bool × Bool × Bool :=
  (χ a b c, χ b c d, χ c d a, χ d a b)

/-- Forbidden alternating 4-tuple patterns (`+-+-` and `-+-+`) ruled out by `geo4`. -/
def isForbiddenCyc4 (p : Bool × Bool × Bool × Bool) : Bool :=
  (p == (true, false, true, false)) || (p == (false, true, false, true))

/-- The 6 convex 4-tuple patterns on `(a, b, c, d)` (equivalently boundary sum `= 0`). -/
def isConvexCyc4 (p : Bool × Bool × Bool × Bool) : Bool :=
  (p == (true, true, true, true)) ||
  (p == (false, false, false, false)) ||
  (p == (true, true, false, false)) ||
  (p == (false, false, true, true)) ||
  (p == (false, true, true, false)) ||
  (p == (true, false, false, true))

/-- Tier A (`geo4` / Generalized Signotopes, `OEIS A328377`): no sorted 4-tuple has
cyclic pattern `+-+-` or `-+-+`. -/
def SatisfiesGeo4 {n : ℕ} (χ : SignMap n) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → isForbiddenCyc4 (cyc4Pattern χ a b c d) = false

/-- Tier A' (Full Knuth CC Axiom 5 over all `P(n, 5)` ordered 5-tuples of distinct indices). -/
def SatisfiesAX5Full {n : ℕ} (χ : SignMap n) : Prop :=
  ∀ p1 p2 p3 p4 p5 : Fin n, PairwiseDistinct5 p1 p2 p3 p4 p5 →
    χ p1 p2 p3 = true → χ p1 p2 p4 = true → χ p1 p2 p5 = true →
    χ p1 p3 p4 = true → χ p1 p4 p5 = true →
    χ p1 p3 p5 = true

/-- Dumitru's `Reduced AX5` loop restricting `p3 < p4` and `p3 < p5` (`P(n, 5) / 3` tuples). -/
def SatisfiesAX5Reduced {n : ℕ} (χ : SignMap n) : Prop :=
  ∀ p1 p2 p3 p4 p5 : Fin n, PairwiseDistinct5 p1 p2 p3 p4 p5 →
    p3 < p4 → p3 < p5 →
    χ p1 p2 p3 = true → χ p1 p2 p4 = true → χ p1 p2 p5 = true →
    χ p1 p3 p4 = true → χ p1 p4 p5 = true →
    χ p1 p3 p5 = true

/-- Tier B (Knuth CC-Systems / Pseudoline arrangements): alternating + `geo4` + full `AX5`. -/
def IsCCSystem {n : ℕ} (χ : SignMap n) : Prop :=
  IsAlternating χ ∧ SatisfiesGeo4 χ ∧ SatisfiesAX5Full χ

/-- Tier C (Rank-3 Signotopes, `OEIS A006245`): at most one sign change along the
lexicographically ordered 4-tuple `(χ(a,b,c), χ(a,b,d), χ(a,c,d), χ(b,c,d))`. -/
def isSignotopeQuad (s0 s1 s2 s3 : Bool) : Bool :=
  let c01 : Nat := if s0 != s1 then 1 else 0
  let c12 : Nat := if s1 != s2 then 1 else 0
  let c23 : Nat := if s2 != s3 then 1 else 0
  c01 + c12 + c23 ≤ 1

/-- Tier C predicate on all sorted 4-tuples `a < b < c < d`. -/
def IsRank3Signotope {n : ℕ} (χ : SignMap n) : Prop :=
  IsAlternating χ ∧
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    isSignotopeQuad (χ a b c) (χ a b d) (χ a c d) (χ b c d) = true

/-- A `k`-element subset `S ⊆ Fin n` is a convex `k`-gon in `χ` iff every 4-subset
of `S` is convex. -/
def IsConvexKGonChirotope {n : ℕ} (χ : SignMap n) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  S.card = k ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    isConvexCyc4 (cyc4Pattern χ a b c d) = true

/-- `χ` contains no convex `k`-gon. -/
def NoConvexKGonChirotope {n : ℕ} (χ : SignMap n) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), ¬ IsConvexKGonChirotope χ S k

/-- Canonical alternating extension of a strictly-ordered triple predicate `f` on `Fin n`. -/
def altOfOrdered {n : ℕ} (f : Fin n → Fin n → Fin n → Bool) (a b c : Fin n) : Bool :=
  if a < b then
    if b < c then f a b c
    else if a < c then !f a c b
    else f c a b
  else
    if a < c then !f b a c
    else if b < c then f b c a
    else !f c b a

end ErdosSzekeres33
