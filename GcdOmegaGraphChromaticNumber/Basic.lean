/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.Elementary
public import GcdOmegaGraphChromaticNumber.PlateauCerts
public import GcdOmegaGraphChromaticNumber.NestedCerts
public import GcdOmegaGraphChromaticNumber.HistCerts
public import GcdOmegaGraphChromaticNumber.AnalyticTail
import Mathlib.Tactic.Linarith

/-!
# gcd-Omega graphs have chromatic number pi(n/2^k) + 1 (`GcdOmegaGraphChromaticNumber`)

Complete 100% pure-kernel formalization of all 6 frozen theorems in `Challenge.lean` / `Graph.lean`:
- `coprimeColour_proper`, `small_ratio`, `scaled_clique`, `chromaticNumber_lower`, `plateau_scaling`
  (re-exported from `GcdOmegaGraphChromaticNumber.Elementary`)
- `chromaticNumber_eq`: exact chromatic number `χ(G(n, k)) = π(⌊n / 2^k⌋) + 1` for all `n ≥ 1, k ≥ 0`,
  assembled unconditionally across five exhaustive regimes:
  1. `n / 2^k < 2`: edgeless (`Elementary.small_ratio`)
  2. `2 ≤ n / 2^k < 211`: 46 pure-kernel plateau certificates (`PlateauCerts.plateau_lt_211`)
  3. `211 ≤ n / 2^k` and `n / 2^k ≤ 8192`: 18 pure-kernel nested checks (`NestedCerts.nc_211_8192`)
  4. `8192 ≤ n / 2^k ≤ 2^{48}`: 2 pure-kernel histogram DP certificates (`HistCerts.hc_8192_2pow48`)
  5. `2^{48} ≤ n / 2^k`: zero-integral elementary analytic tail (`AnalyticTail.analytic_tail_ge_2pow48`)

Zero `sorry`, zero `native_decide`, zero external hypotheses, strictly standard Lean axioms.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber

/-- C. The exact chromatic number for all positive sizes and nonnegative k. -/
theorem chromaticNumber_eq (n k : ℕ) (hn : 1 ≤ n) :
    (graph n k).chromaticNumber = ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  have hlower := chromaticNumber_lower n k hn
  have hupper : (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
    by_cases h2 : n / 2 ^ k < 2
    · have hsmall : n < 2 * 2 ^ k := by
        have h2k : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
        have := Nat.lt_div_mul_add (a := n) h2k
        nlinarith
      have hsr := small_ratio n k hn hsmall
      rw [hsr.2.1, hsr.2.2]
      simp
    · by_cases h211 : n / 2 ^ k < 211
      · exact Plateaus.plateau_lt_211 n k hn (by omega) h211
      · by_cases h8192 : (n : ℚ) / (2 : ℚ) ^ k ≤ 8192
        · exact NestedCheck.nc_211_8192 n k (by omega) h8192
        · by_cases h48 : (n : ℚ) / (2 : ℚ) ^ k ≤ (2 : ℚ) ^ 48
          · exact HistCerts.hc_8192_2pow48 (by linarith) h48
          · exact AnalyticTail.analytic_tail_ge_2pow48 (by linarith)
  exact le_antisymm hupper hlower

end GcdOmegaGraphChromaticNumber
