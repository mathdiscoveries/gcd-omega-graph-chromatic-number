/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.NestedCheck
import Mathlib.Tactic.Linarith

/-!
# Certified NC intervals covering `[211, 8192]`

18 pure-kernel `decide +kernel` checks of consecutive intervals (`nc_01`, from `211`,
through `nc_18`, ending at `8192`) proving `nc_211_8192`, regime 3 of the five-regime
assembly in `GcdOmegaGraphChromaticNumber.Basic`.

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.NestedCheck

private theorem nc_01 : checkNC 211 235 = true := by decide +kernel
private theorem nc_02 : checkNC 235 259 = true := by decide +kernel
private theorem nc_03 : checkNC 259 288 = true := by decide +kernel
private theorem nc_04 : checkNC 288 340 = true := by decide +kernel
private theorem nc_05 : checkNC 340 385 = true := by decide +kernel
private theorem nc_06 : checkNC 385 439 = true := by decide +kernel
private theorem nc_07 : checkNC 439 528 = true := by decide +kernel
private theorem nc_08 : checkNC 528 646 = true := by decide +kernel
private theorem nc_09 : checkNC 646 811 = true := by decide +kernel
private theorem nc_10 : checkNC 811 1009 = true := by decide +kernel
private theorem nc_11 : checkNC 1009 1288 = true := by decide +kernel
private theorem nc_12 : checkNC 1288 1663 = true := by decide +kernel
private theorem nc_13 : checkNC 1663 2224 = true := by decide +kernel
private theorem nc_14 : checkNC 2224 2995 = true := by decide +kernel
private theorem nc_15 : checkNC 2995 4078 = true := by decide +kernel
private theorem nc_16 : checkNC 4078 5641 = true := by decide +kernel
private theorem nc_17 : checkNC 5641 7909 = true := by decide +kernel
private theorem nc_18 : checkNC 7909 8192 = true := by decide +kernel

/-- Pure-kernel upper bound on `[211, 8192]`:
for all `n, k` with `211 ≤ n / 2^k` and `(n : ℚ) / 2^k ≤ 8192`,
`(graph n k).chromaticNumber ≤ π(n / 2^k) + 1`. -/
theorem nc_211_8192 (n k : ℕ) (hlo : 211 ≤ n / 2 ^ k)
    (hhi : (n : ℚ) / (2 : ℚ) ^ k ≤ 8192) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  have hlt_imp : ∀ m : ℕ, n / 2 ^ k < m → (n : ℚ) / (2 : ℚ) ^ k ≤ (m : ℚ) := by
    intro m hm
    have h2k : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have h1 : n < m * 2 ^ k := by
      have := Nat.lt_div_mul_add h2k (a := n)
      have : n / 2 ^ k + 1 ≤ m := hm
      nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
    exact_mod_cast le_of_lt h1
  by_cases h1 : n / 2 ^ k < 235
  · exact nc_interval_upper nc_01 n k hlo (hlt_imp 235 h1)
  by_cases h2 : n / 2 ^ k < 259
  · exact nc_interval_upper nc_02 n k (by omega) (hlt_imp 259 h2)
  by_cases h3 : n / 2 ^ k < 288
  · exact nc_interval_upper nc_03 n k (by omega) (hlt_imp 288 h3)
  by_cases h4 : n / 2 ^ k < 340
  · exact nc_interval_upper nc_04 n k (by omega) (hlt_imp 340 h4)
  by_cases h5 : n / 2 ^ k < 385
  · exact nc_interval_upper nc_05 n k (by omega) (hlt_imp 385 h5)
  by_cases h6 : n / 2 ^ k < 439
  · exact nc_interval_upper nc_06 n k (by omega) (hlt_imp 439 h6)
  by_cases h7 : n / 2 ^ k < 528
  · exact nc_interval_upper nc_07 n k (by omega) (hlt_imp 528 h7)
  by_cases h8 : n / 2 ^ k < 646
  · exact nc_interval_upper nc_08 n k (by omega) (hlt_imp 646 h8)
  by_cases h9 : n / 2 ^ k < 811
  · exact nc_interval_upper nc_09 n k (by omega) (hlt_imp 811 h9)
  by_cases h10 : n / 2 ^ k < 1009
  · exact nc_interval_upper nc_10 n k (by omega) (hlt_imp 1009 h10)
  by_cases h11 : n / 2 ^ k < 1288
  · exact nc_interval_upper nc_11 n k (by omega) (hlt_imp 1288 h11)
  by_cases h12 : n / 2 ^ k < 1663
  · exact nc_interval_upper nc_12 n k (by omega) (hlt_imp 1663 h12)
  by_cases h13 : n / 2 ^ k < 2224
  · exact nc_interval_upper nc_13 n k (by omega) (hlt_imp 2224 h13)
  by_cases h14 : n / 2 ^ k < 2995
  · exact nc_interval_upper nc_14 n k (by omega) (hlt_imp 2995 h14)
  by_cases h15 : n / 2 ^ k < 4078
  · exact nc_interval_upper nc_15 n k (by omega) (hlt_imp 4078 h15)
  by_cases h16 : n / 2 ^ k < 5641
  · exact nc_interval_upper nc_16 n k (by omega) (hlt_imp 5641 h16)
  by_cases h17 : n / 2 ^ k < 7909
  · exact nc_interval_upper nc_17 n k (by omega) (hlt_imp 7909 h17)
  exact nc_interval_upper nc_18 n k (by omega) hhi

end GcdOmegaGraphChromaticNumber.NestedCheck
