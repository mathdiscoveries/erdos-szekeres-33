module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Census6

/-!
# Proposition 16 (1): the `cc` count on `Fin 6`

The `2^20` masks are split by their high ten bits into 16 slices of 64 high parts;
each slice count `cntHi6 tblCC 6 (64 * j)` is evaluated by the kernel.
-/

@[expose] public section

namespace ErdosSzekeres33

theorem census6CC_slice0 : cntHi6 tblCC 6 0 = 936 := by
  decide +kernel

theorem census6CC_slice1 : cntHi6 tblCC 6 64 = 786 := by
  decide +kernel

theorem census6CC_slice2 : cntHi6 tblCC 6 128 = 786 := by
  decide +kernel

theorem census6CC_slice3 : cntHi6 tblCC 6 192 = 936 := by
  decide +kernel

theorem census6CC_slice4 : cntHi6 tblCC 6 256 = 786 := by
  decide +kernel

theorem census6CC_slice5 : cntHi6 tblCC 6 320 = 0 := by
  decide +kernel

theorem census6CC_slice6 : cntHi6 tblCC 6 384 = 936 := by
  decide +kernel

theorem census6CC_slice7 : cntHi6 tblCC 6 448 = 786 := by
  decide +kernel

theorem census6CC_slice8 : cntHi6 tblCC 6 512 = 786 := by
  decide +kernel

theorem census6CC_slice9 : cntHi6 tblCC 6 576 = 936 := by
  decide +kernel

theorem census6CC_slice10 : cntHi6 tblCC 6 640 = 0 := by
  decide +kernel

theorem census6CC_slice11 : cntHi6 tblCC 6 704 = 786 := by
  decide +kernel

theorem census6CC_slice12 : cntHi6 tblCC 6 768 = 936 := by
  decide +kernel

theorem census6CC_slice13 : cntHi6 tblCC 6 832 = 786 := by
  decide +kernel

theorem census6CC_slice14 : cntHi6 tblCC 6 896 = 786 := by
  decide +kernel

theorem census6CC_slice15 : cntHi6 tblCC 6 960 = 936 := by
  decide +kernel

theorem census6CC_total : cntHi6 tblCC 10 0 = 11904 := by
  rw [cntHi6_ten, census6CC_slice0, census6CC_slice1, census6CC_slice2, census6CC_slice3,
    census6CC_slice4, census6CC_slice5, census6CC_slice6, census6CC_slice7, census6CC_slice8,
    census6CC_slice9, census6CC_slice10, census6CC_slice11, census6CC_slice12, census6CC_slice13,
    census6CC_slice14, census6CC_slice15]

theorem census6_cc : countMasks6 IsCCSystem = 11904 := by
  rw [countMasks6_eq _ tblCC cc_iff_ok6]
  exact census6CC_total

end ErdosSzekeres33
