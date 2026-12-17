module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Census6

/-!
# Proposition 16 (1): the `geo4` count on `Fin 6`

The `2^20` masks are split by their high ten bits into 16 slices of 64 high parts;
each slice count `cntHi6 tblGeo4 6 (64 * j)` is evaluated by the kernel.
-/

@[expose] public section

namespace ErdosSzekeres33

theorem census6Geo4_slice0 : cntHi6 tblGeo4 6 0 = 13052 := by
  decide +kernel

theorem census6Geo4_slice1 : cntHi6 tblGeo4 6 64 = 11852 := by
  decide +kernel

theorem census6Geo4_slice2 : cntHi6 tblGeo4 6 128 = 11852 := by
  decide +kernel

theorem census6Geo4_slice3 : cntHi6 tblGeo4 6 192 = 13052 := by
  decide +kernel

theorem census6Geo4_slice4 : cntHi6 tblGeo4 6 256 = 11852 := by
  decide +kernel

theorem census6Geo4_slice5 : cntHi6 tblGeo4 6 320 = 0 := by
  decide +kernel

theorem census6Geo4_slice6 : cntHi6 tblGeo4 6 384 = 13052 := by
  decide +kernel

theorem census6Geo4_slice7 : cntHi6 tblGeo4 6 448 = 11852 := by
  decide +kernel

theorem census6Geo4_slice8 : cntHi6 tblGeo4 6 512 = 11852 := by
  decide +kernel

theorem census6Geo4_slice9 : cntHi6 tblGeo4 6 576 = 13052 := by
  decide +kernel

theorem census6Geo4_slice10 : cntHi6 tblGeo4 6 640 = 0 := by
  decide +kernel

theorem census6Geo4_slice11 : cntHi6 tblGeo4 6 704 = 11852 := by
  decide +kernel

theorem census6Geo4_slice12 : cntHi6 tblGeo4 6 768 = 13052 := by
  decide +kernel

theorem census6Geo4_slice13 : cntHi6 tblGeo4 6 832 = 11852 := by
  decide +kernel

theorem census6Geo4_slice14 : cntHi6 tblGeo4 6 896 = 11852 := by
  decide +kernel

theorem census6Geo4_slice15 : cntHi6 tblGeo4 6 960 = 13052 := by
  decide +kernel

theorem census6Geo4_total : cntHi6 tblGeo4 10 0 = 173128 := by
  rw [cntHi6_ten, census6Geo4_slice0, census6Geo4_slice1, census6Geo4_slice2, census6Geo4_slice3,
    census6Geo4_slice4, census6Geo4_slice5, census6Geo4_slice6, census6Geo4_slice7,
    census6Geo4_slice8, census6Geo4_slice9, census6Geo4_slice10, census6Geo4_slice11,
    census6Geo4_slice12, census6Geo4_slice13, census6Geo4_slice14, census6Geo4_slice15]

theorem census6_geo4 : countMasks6 SatisfiesGeo4 = 173128 := by
  rw [countMasks6_eq _ tblGeo4 geo4_iff_ok6]
  exact census6Geo4_total

end ErdosSzekeres33
