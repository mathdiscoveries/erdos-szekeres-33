module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Census6

/-!
# Proposition 16 (1): the `ax5` count on `Fin 6`

The `2^20` masks are split by their high ten bits into 16 slices of 64 high parts;
each slice count `cntHi6 tblAX5 6 (64 * j)` is evaluated by the kernel.
-/

@[expose] public section

namespace ErdosSzekeres33

theorem census6AX5_slice0 : cntHi6 tblAX5 6 0 = 1488 := by
  decide +kernel

theorem census6AX5_slice1 : cntHi6 tblAX5 6 64 = 1488 := by
  decide +kernel

theorem census6AX5_slice2 : cntHi6 tblAX5 6 128 = 1488 := by
  decide +kernel

theorem census6AX5_slice3 : cntHi6 tblAX5 6 192 = 1488 := by
  decide +kernel

theorem census6AX5_slice4 : cntHi6 tblAX5 6 256 = 1488 := by
  decide +kernel

theorem census6AX5_slice5 : cntHi6 tblAX5 6 320 = 1488 := by
  decide +kernel

theorem census6AX5_slice6 : cntHi6 tblAX5 6 384 = 1488 := by
  decide +kernel

theorem census6AX5_slice7 : cntHi6 tblAX5 6 448 = 1488 := by
  decide +kernel

theorem census6AX5_slice8 : cntHi6 tblAX5 6 512 = 1488 := by
  decide +kernel

theorem census6AX5_slice9 : cntHi6 tblAX5 6 576 = 1488 := by
  decide +kernel

theorem census6AX5_slice10 : cntHi6 tblAX5 6 640 = 1488 := by
  decide +kernel

theorem census6AX5_slice11 : cntHi6 tblAX5 6 704 = 1488 := by
  decide +kernel

theorem census6AX5_slice12 : cntHi6 tblAX5 6 768 = 1488 := by
  decide +kernel

theorem census6AX5_slice13 : cntHi6 tblAX5 6 832 = 1488 := by
  decide +kernel

theorem census6AX5_slice14 : cntHi6 tblAX5 6 896 = 1488 := by
  decide +kernel

theorem census6AX5_slice15 : cntHi6 tblAX5 6 960 = 1488 := by
  decide +kernel

theorem census6AX5_total : cntHi6 tblAX5 10 0 = 23808 := by
  rw [cntHi6_ten, census6AX5_slice0, census6AX5_slice1, census6AX5_slice2, census6AX5_slice3,
    census6AX5_slice4, census6AX5_slice5, census6AX5_slice6, census6AX5_slice7,
    census6AX5_slice8, census6AX5_slice9, census6AX5_slice10, census6AX5_slice11,
    census6AX5_slice12, census6AX5_slice13, census6AX5_slice14, census6AX5_slice15]

theorem census6_ax5 : countMasks6 SatisfiesAX5Full = 23808 := by
  rw [countMasks6_eq _ tblAX5 ax5_iff_ok6]
  exact census6AX5_total

end ErdosSzekeres33
