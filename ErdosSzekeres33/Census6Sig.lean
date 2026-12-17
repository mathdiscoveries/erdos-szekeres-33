module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import ErdosSzekeres33.Census6

/-!
# Proposition 16 (1): the `sig` count on `Fin 6`

The `2^20` masks are split by their high ten bits into 16 slices of 64 high parts;
each slice count `cntHi6 tblSig 6 (64 * j)` is evaluated by the kernel.
-/

@[expose] public section

namespace ErdosSzekeres33

theorem census6Sig_slice0 : cntHi6 tblSig 6 0 = 119 := by
  decide +kernel

theorem census6Sig_slice1 : cntHi6 tblSig 6 64 = 96 := by
  decide +kernel

theorem census6Sig_slice2 : cntHi6 tblSig 6 128 = 0 := by
  decide +kernel

theorem census6Sig_slice3 : cntHi6 tblSig 6 192 = 143 := by
  decide +kernel

theorem census6Sig_slice4 : cntHi6 tblSig 6 256 = 0 := by
  decide +kernel

theorem census6Sig_slice5 : cntHi6 tblSig 6 320 = 0 := by
  decide +kernel

theorem census6Sig_slice6 : cntHi6 tblSig 6 384 = 0 := by
  decide +kernel

theorem census6Sig_slice7 : cntHi6 tblSig 6 448 = 96 := by
  decide +kernel

theorem census6Sig_slice8 : cntHi6 tblSig 6 512 = 96 := by
  decide +kernel

theorem census6Sig_slice9 : cntHi6 tblSig 6 576 = 0 := by
  decide +kernel

theorem census6Sig_slice10 : cntHi6 tblSig 6 640 = 0 := by
  decide +kernel

theorem census6Sig_slice11 : cntHi6 tblSig 6 704 = 0 := by
  decide +kernel

theorem census6Sig_slice12 : cntHi6 tblSig 6 768 = 143 := by
  decide +kernel

theorem census6Sig_slice13 : cntHi6 tblSig 6 832 = 0 := by
  decide +kernel

theorem census6Sig_slice14 : cntHi6 tblSig 6 896 = 96 := by
  decide +kernel

theorem census6Sig_slice15 : cntHi6 tblSig 6 960 = 119 := by
  decide +kernel

theorem census6Sig_total : cntHi6 tblSig 10 0 = 908 := by
  rw [cntHi6_ten, census6Sig_slice0, census6Sig_slice1, census6Sig_slice2, census6Sig_slice3,
    census6Sig_slice4, census6Sig_slice5, census6Sig_slice6, census6Sig_slice7,
    census6Sig_slice8, census6Sig_slice9, census6Sig_slice10, census6Sig_slice11,
    census6Sig_slice12, census6Sig_slice13, census6Sig_slice14, census6Sig_slice15]

theorem census6_sig : countMasks6 IsRank3Signotope = 908 := by
  rw [countMasks6_eq _ tblSig sig_iff_ok6]
  exact census6Sig_total

end ErdosSzekeres33
