/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.HistCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 7 Certificates: Pure-kernel histogram verification on `[8192, 2^{48}]`

Two compact `decide +kernel` certificates (`hc_13_28`: `g = 24` on `[2^{13}, 2^{28}]`, and
`hc_27_48`: `g = 12` on `[2^{27}, 2^{48}]`) covering the entire continuous range
`8192 ≤ n / 2^k ≤ 2^{48}`, regime 4 of the five-regime assembly in
`GcdOmegaGraphChromaticNumber.Basic`.

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.HistCerts

open GcdOmegaGraphChromaticNumber.HistCheck

private def aLo24 : List ℕ :=
  [100000, 102930, 105946, 109050, 112246, 115535, 118920, 122405,
   125992, 129683, 133483, 137395, 141421, 145565, 149830, 154221,
   158740, 163391, 168179, 173107, 178179, 183400, 188774, 194306]

private def aHi24 : List ℕ :=
  [100000, 102931, 105947, 109051, 112247, 115536, 118921, 122406,
   125993, 129684, 133484, 137396, 141422, 145566, 149831, 154222,
   158741, 163392, 168180, 173108, 178180, 183401, 188775, 194307]

private def aLo12 : List ℕ :=
  [100000, 105946, 112246, 118920, 125992, 133483,
   141421, 149830, 158740, 168179, 178179, 188774]

private def aHi12 : List ℕ :=
  [100000, 105947, 112247, 118921, 125993, 133484,
   141422, 149831, 158741, 168180, 178180, 188775]

private theorem hc_13_28 : checkHCBlock 24 13 28 aLo24 aHi24 = true := by decide +kernel

private theorem hc_27_48 : checkHCBlock 12 27 48 aLo12 aHi12 = true := by decide +kernel

/-- Main Section 7 certificate: for all `n, k` with `8192 ≤ n / 2^k ≤ 2^{48}`,
`χ(G(n, k)) ≤ π(⌊n / 2^k⌋) + 1`. -/
theorem hc_8192_2pow48 {n k : ℕ}
    (hlo : (8192 : ℚ) ≤ (n : ℚ) / (2 : ℚ) ^ k)
    (hhi : (n : ℚ) / (2 : ℚ) ^ k ≤ (2 : ℚ) ^ 48) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  by_cases hmid : (n : ℚ) / (2 : ℚ) ^ k ≤ (2 : ℚ) ^ 28
  · exact hc_block_upper hc_13_28 (by norm_num at hlo ⊢; linarith) hmid
  · exact hc_block_upper hc_27_48 (by norm_num at hmid ⊢; linarith) hhi

end GcdOmegaGraphChromaticNumber.HistCerts
