# `ErdosSzekeres33` Library Directory

Core Lean 4 + Mathlib (`v4.35.0`) proof modules backing `Solution.lean` and the 17 Palomar-compared theorems in `Challenge.lean`:

- `Defs.lean` — Core planar geometry (`ℝ × ℝ`), convex-layer signature, and combinatorial chirotope / orientation-axiom definitions.
- `AX5Equiv.lean` — Theorem 2.1 (universal Reduced = Full `AX5` equivalence, clause-set identity, and closed-form count `n(n-1)(n-2)(n-3)(n-4)/3`), Corollary 1.3 (`w_i = 5` algebraic elimination and 64-completion audit), Theorem 2.2 (`n = 5` hierarchy census, `ES_{geo4}(4) ≤ 5`, `ES_{AX5}(4) ≤ 5`, and `ES_T(4) = 9`), and Theorem 2.3 (`ES_{geo4}(5) ≥ 11`).
- `ConvexLayers.lean` — Convex-layer peeling foundations, Theorem 1.1 (`6 ≤ r ≤ 11` and bijective DP census for `n = 33, k = 7`), and Theorem 1.2 (supporting-chord and far-chain visibility inequalities in `ℝ²`).
- `CupCapAndValtr.lean` — Self-contained 1935 Erdős–Szekeres cup-cap upper bound and sharpness construction in `ℝ²`, Prong 3 cup-cap walls (`33, 34, 35` and `126`), central projection `Φ̃(x,y) = (x/y, -1/y)`, and Theorem 1.4 (Strong Valtr cluster bounds, assuming the outward-chain gluing law in a common central-projection frame: `m ≥ 4` clusters all of size `≥ 2` are impossible; `m = 3` gives `≤ 18` points when all three have size `≥ 2` and `≤ 28` points with one singleton and two clusters of size `≥ 2`).
- `ETVWitnesses.lean` — Upper-cap / lower-cup convex-gon decomposition and universal Erdős–Tuza–Valtr lower-bound construction in `ℝ²`, certifying avoiders of sizes `25` and `31`, giving `N_force(7,5,6) ≥ 26` and `N_force(7,6,7) ≥ 32`, plus `16`- and `32`-point witnesses for `ES(6) ≥ 17` and `ES(7) ≥ 33`.
- `Census6.lean`, `Census6Geo4.lean`, `Census6AX5.lean`, `Census6CC.lean`, `Census6Sig.lean` — Proposition 16 (Part 1): the bitmask encoding `signMap6OfMask` yields an alternating sign map for every mask, every alternating sign map on `Fin 6` agrees on all pairwise-distinct triples with the image of exactly one mask, and the exact `n = 6` census over all `2^20 = 1,048,576` masks (`173,128` `geo4`, `23,808` `AX5`, `11,904` CC, `908` rank-3 signotopes).
- `Sanity.lean` — Hypothesis-satisfiability witnesses, conditional-on-open-problem receipt (`thm1_1_layer_bounds_conditional`), and affirmative/negative definition calibration checks.
- `Verify.lean` — `279` `#print axioms` queries: `262` explicitly listed theorems and lemmas of the `ErdosSzekeres33` library (excluding the `104` calibration declarations in `Sanity.lean`), plus the `17` compared theorems as proved in `Solution.lean`.
- `BARRIERS.md` — Explicit scope boundary separating Lean-proved theorems from external compute-scale evidence and open problems.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
