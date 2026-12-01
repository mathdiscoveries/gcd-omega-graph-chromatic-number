/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.ChebyshevCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Explicit elementary Chebyshev prime-counting bounds (0 external hypotheses)

Instantiates `ChebyshevCore` using zero-calculus monotonicity (`Real.log_le_sub_one_of_pos`)
and pure-dyadic finite cut chains `u = x^{1/2}, x/2^K, ..., x/2, x` to prove:
- `pi_lower_524288`:  `x ≥ 524288   → (916 / 1000) * x / log x ≤ π(⌊x⌋₊)`
- `pi_upper_524288`:  `x ≥ 524288   → π(⌊x⌋₊) ≤ (1268 / 1000) * x / log x`
- `pi_lower_1e8`:     `x ≥ 10^8     → (921 / 1000) * x / log x ≤ π(⌊x⌋₊)`
- `pi_upper_1e8`:     `x ≥ 10^8     → π(⌊x⌋₊) ≤ (1203 / 1000) * x / log x`
- `pi_upper_exp100`:  `x ≥ exp 100  → π(⌊x⌋₊) ≤ (1122 / 1000) * x / log x`

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.Chebyshev

/-! ## Section 1: Zero-calculus monotonicity of `log x / x^α` -/

/-- For `0 < α`, `0 < x₀ ≤ x`, and `1 ≤ α * log x₀`, we have `log x / x^α ≤ log x₀ / x₀^α`. -/
lemma log_div_rpow_le {α x₀ x : ℝ} (hα : 0 < α) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hL : 1 ≤ α * Real.log x₀) :
    Real.log x / x ^ α ≤ Real.log x₀ / x₀ ^ α := by
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hr_ge : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
  set u := (x / x₀) ^ α
  have hu_ge : 1 ≤ u := Real.one_le_rpow hr_ge (le_of_lt hα)
  have hu_pos : 0 < u := by linarith
  have hlogu : Real.log u = α * (Real.log x - Real.log x₀) := by
    simp only [u, Real.log_rpow (div_pos hx_pos hx₀), Real.log_div hx_pos.ne' hx₀.ne']
  have hle1 : α * (Real.log x - Real.log x₀) ≤ u - 1 := by
    rw [← hlogu]; exact Real.log_le_sub_one_of_pos hu_pos
  have hle2 : u - 1 ≤ α * Real.log x₀ * (u - 1) := by
    nlinarith
  have hle3 : α * Real.log x ≤ α * (u * Real.log x₀) := by linarith
  have hle4 : Real.log x ≤ u * Real.log x₀ := le_of_mul_le_mul_left hle3 hα
  have hu_eq : u = x ^ α / x₀ ^ α := Real.div_rpow (le_of_lt hx_pos) (le_of_lt hx₀) α
  rw [hu_eq] at hle4
  have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hx0a_pos : 0 < x₀ ^ α := Real.rpow_pos_of_pos hx₀ α
  rw [div_le_div_iff₀ hxa_pos hx0a_pos]
  have hmul := mul_le_mul_of_nonneg_right hle4 (le_of_lt hx0a_pos)
  have hsimp : x ^ α / x₀ ^ α * Real.log x₀ * x₀ ^ α = Real.log x₀ * x ^ α := by
    field_simp
  linarith

lemma log_div_self_le {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hL : 1 ≤ Real.log x₀) :
    Real.log x / x ≤ Real.log x₀ / x₀ := by
  have h := log_div_rpow_le (α := 1) (by norm_num) hx₀ hx (by linarith)
  simpa using h

lemma log_sq_div_self_le {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hL : 2 ≤ Real.log x₀) :
    (Real.log x) ^ 2 / x ≤ (Real.log x₀) ^ 2 / x₀ := by
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have h := log_div_rpow_le (α := 1 / 2) (by norm_num) hx₀ hx (by linarith)
  have hlogx0_nn : 0 ≤ Real.log x₀ := by linarith
  have hlogx_nn : 0 ≤ Real.log x := le_trans hlogx0_nn (Real.log_le_log hx₀ hx)
  have hnn : 0 ≤ Real.log x / x ^ ((1 : ℝ) / 2) := div_nonneg hlogx_nn (by positivity)
  have hsq : (Real.log x / x ^ ((1 : ℝ) / 2)) ^ 2 ≤ (Real.log x₀ / x₀ ^ ((1 : ℝ) / 2)) ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg hlogx0_nn (show (0 : ℝ) ≤ x₀ ^ ((1 : ℝ) / 2) by positivity)]) h
  rw [div_pow, div_pow] at hsq
  have hrx : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]; norm_num
  have hrx0 : (x₀ ^ ((1 : ℝ) / 2)) ^ 2 = x₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx₀)]; norm_num
  rwa [hrx, hrx0] at hsq

lemma log_cube_div_self_le {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hL : 3 ≤ Real.log x₀) :
    (Real.log x) ^ 3 / x ≤ (Real.log x₀) ^ 3 / x₀ := by
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have h := log_div_rpow_le (α := 1 / 3) (by norm_num) hx₀ hx (by linarith)
  have hlogx0_nn : 0 ≤ Real.log x₀ := by linarith
  have hlogx_nn : 0 ≤ Real.log x := le_trans hlogx0_nn (Real.log_le_log hx₀ hx)
  have hnn : 0 ≤ Real.log x / x ^ ((1 : ℝ) / 3) := div_nonneg hlogx_nn (by positivity)
  have hcb : (Real.log x / x ^ ((1 : ℝ) / 3)) ^ 3 ≤ (Real.log x₀ / x₀ ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ hnn h 3
  rw [div_pow, div_pow] at hcb
  have hrx : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]; norm_num
  have hrx0 : (x₀ ^ ((1 : ℝ) / 3)) ^ 3 = x₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx₀)]; norm_num
  rwa [hrx, hrx0] at hcb

private lemma rpow_ge_of_pow_le {r x : ℝ} {n : ℕ} (hn : 0 < n) (hr : 0 ≤ r) (_hx : 0 ≤ x)
    (h : r ^ n ≤ x) : r ≤ x ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
  exact h1

/-! ## Section 2: Generic lower bound engine for `π(⌊x⌋₊)` -/

private lemma pi_lower_generic {x₀ x L₁ r2 r3 r4 : ℝ}
    (hx₀ : 30 ≤ x₀) (hx : x₀ ≤ x)
    (hL0 : 3 ≤ Real.log x₀) (hL1 : Real.log x₀ ≤ L₁)
    (hr2_pos : 0 < r2) (hr2 : r2 ^ 2 ≤ x₀)
    (hr3_pos : 0 < r3) (hr3 : r3 ^ 3 ≤ x₀)
    (hr4_pos : 0 < r4) (hr4 : r4 ^ 4 ≤ x₀) :
    ((0.921292 : ℝ) - 5 * L₁ / x₀
      - (1.10556 / r2 + (0.35 * L₁ ^ 2 + 30) / x₀)
      - (1.10556 / r3 ^ 2 + (0.16 * L₁ ^ 2 + 30) / x₀)
      - (1 / 0.693147) * (1.10556 * L₁ / r4 ^ 3 + 0.0875 * L₁ ^ 3 / x₀ + 30 * L₁ / x₀)) *
      x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hL1_pos : 0 < L₁ := by linarith
  have hlogx0_nn : 0 ≤ Real.log x₀ := by linarith
  -- Monotonicity ratios
  have hlog1 : Real.log x / x ≤ L₁ / x₀ :=
    le_trans (log_div_self_le hx₀_pos hx (by linarith)) (div_le_div_of_nonneg_right hL1 (le_of_lt hx₀_pos))
  have hlog2 : (Real.log x) ^ 2 / x ≤ L₁ ^ 2 / x₀ :=
    le_trans (log_sq_div_self_le hx₀_pos hx (by linarith))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlogx0_nn hL1 2) (le_of_lt hx₀_pos))
  have hlog3 : (Real.log x) ^ 3 / x ≤ L₁ ^ 3 / x₀ :=
    le_trans (log_cube_div_self_le hx₀_pos hx (by linarith))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlogx0_nn hL1 3) (le_of_lt hx₀_pos))
  -- Root lower bounds on x
  have hx_r2 : r2 ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 := rpow_ge_of_pow_le (n := 2) (by decide) (le_of_lt hr2_pos) (le_of_lt hx₀_pos) hr2
    have h2 : x₀ ^ ((1 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (le_of_lt hx₀_pos) hx (by norm_num)
    norm_num at h1; linarith
  have hx_r3 : r3 ≤ x ^ ((1 : ℝ) / 3) := by
    have h1 := rpow_ge_of_pow_le (n := 3) (by decide) (le_of_lt hr3_pos) (le_of_lt hx₀_pos) hr3
    have h2 : x₀ ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (le_of_lt hx₀_pos) hx (by norm_num)
    norm_num at h1; linarith
  have hx_r4 : r4 ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 := rpow_ge_of_pow_le (n := 4) (by decide) (le_of_lt hr4_pos) (le_of_lt hx₀_pos) hr4
    have h2 : x₀ ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (le_of_lt hx₀_pos) hx (by norm_num)
    norm_num at h1; linarith
  have hx0_r4 : r4 ≤ x₀ ^ ((1 : ℝ) / 4) := by
    have h1 := rpow_ge_of_pow_le (n := 4) (by decide) (le_of_lt hr4_pos) (le_of_lt hx₀_pos) hr4
    norm_num at h1; exact h1
  -- Bound each piece divided by x
  have hpsi_lo : (0.921292 : ℝ) - 5 * L₁ / x₀ ≤ psi x / x := by
    have h1 := psi_lower (by linarith : 30 ≤ x)
    have h2 : (0.921292 * x - 5 * Real.log x + 5.8) / x ≤ psi x / x :=
      div_le_div_of_nonneg_right h1 (le_of_lt hx_pos)
    have hrew : (0.921292 * x - 5 * Real.log x + 5.8) / x =
        0.921292 - 5 * (Real.log x / x) + 5.8 / x := by field_simp
    have h58 : (0 : ℝ) ≤ 5.8 / x := by positivity
    have h5rew : 5 * L₁ / x₀ = 5 * (L₁ / x₀) := by ring
    linarith
  have hpsi2 : psi (x ^ ((1 : ℝ) / 2)) / x ≤ 1.10556 / r2 + (0.35 * L₁ ^ 2 + 30) / x₀ := by
    have hge1 : 1 ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have hu := psi_upper hge1
    rw [Real.log_rpow hx_pos] at hu
    have hdiv := div_le_div_of_nonneg_right hu (le_of_lt hx_pos)
    have hratio : x ^ ((1 : ℝ) / 2) / x ≤ 1 / r2 := by
      have hmul : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hpos2 : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx_pos _
      rw [div_le_div_iff₀ hx_pos hr2_pos, one_mul]
      have hle : x ^ ((1 : ℝ) / 2) * r2 ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hx_r2 hpos2.le
      linarith
    have h30 : (30 : ℝ) / x ≤ 30 / x₀ := div_le_div_of_nonneg_left (by norm_num) hx₀_pos hx
    have hrew : (1.10556 * x ^ ((1 : ℝ) / 2) + 1.40 * ((1 : ℝ) / 2 * Real.log x) ^ 2 + 30) / x =
        1.10556 * (x ^ ((1 : ℝ) / 2) / x) + 0.35 * ((Real.log x) ^ 2 / x) + 30 / x := by
      field_simp; ring
    have hrew2 : 1.10556 / r2 + (0.35 * L₁ ^ 2 + 30) / x₀ =
        1.10556 * (1 / r2) + 0.35 * (L₁ ^ 2 / x₀) + 30 / x₀ := by ring
    linarith
  have hpsi3 : psi (x ^ ((1 : ℝ) / 3)) / x ≤ 1.10556 / r3 ^ 2 + (0.16 * L₁ ^ 2 + 30) / x₀ := by
    have hge1 : 1 ≤ x ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    have hu := psi_upper hge1
    rw [Real.log_rpow hx_pos] at hu
    have hdiv := div_le_div_of_nonneg_right hu (le_of_lt hx_pos)
    have hratio : x ^ ((1 : ℝ) / 3) / x ≤ 1 / r3 ^ 2 := by
      have hmul : x ^ ((1 : ℝ) / 3) * (x ^ ((1 : ℝ) / 3)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos), ← Real.rpow_add hx_pos]; norm_num
      have hpos3 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx_pos _
      have hsq3 : r3 ^ 2 ≤ (x ^ ((1 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ (le_of_lt hr3_pos) hx_r3 2
      rw [div_le_div_iff₀ hx_pos (by positivity : 0 < r3 ^ 2), one_mul]
      have hle : x ^ ((1 : ℝ) / 3) * r3 ^ 2 ≤ x ^ ((1 : ℝ) / 3) * (x ^ ((1 : ℝ) / 3)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq3 hpos3.le
      linarith
    have h30 : (30 : ℝ) / x ≤ 30 / x₀ := div_le_div_of_nonneg_left (by norm_num) hx₀_pos hx
    have hrew : (1.10556 * x ^ ((1 : ℝ) / 3) + 1.40 * ((1 : ℝ) / 3 * Real.log x) ^ 2 + 30) / x =
        1.10556 * (x ^ ((1 : ℝ) / 3) / x) + (1.40 / 9) * ((Real.log x) ^ 2 / x) + 30 / x := by
      field_simp; ring
    have hsq_nn : 0 ≤ (Real.log x) ^ 2 / x := by positivity
    have hrew2 : 1.10556 / r3 ^ 2 + (0.16 * L₁ ^ 2 + 30) / x₀ =
        1.10556 * (1 / r3 ^ 2) + 0.16 * (L₁ ^ 2 / x₀) + 30 / x₀ := by ring
    linarith
  have hpsi4 : (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) / x ≤
      (1 / 0.693147) * (1.10556 * L₁ / r4 ^ 3 + 0.0875 * L₁ ^ 3 / x₀ + 30 * L₁ / x₀) := by
    have hge1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hu := psi_upper hge1
    rw [Real.log_rpow hx_pos] at hu
    have hl2_gt : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog_div : Real.log x / Real.log 2 ≤ Real.log x / 0.693147 :=
      div_le_div_of_nonneg_left (le_of_lt hlogx_pos) (by norm_num) (le_of_lt hl2_gt)
    have hpsi4_nn : 0 ≤ psi (x ^ ((1 : ℝ) / 4)) := psi_nonneg _
    have hstep1 : (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) / x ≤
        (1 / 0.693147) * (Real.log x * psi (x ^ ((1 : ℝ) / 4)) / x) := by
      have hmul := mul_le_mul_of_nonneg_right hlog_div hpsi4_nn
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hx_pos)
      have hrew : Real.log x / 0.693147 * psi (x ^ ((1 : ℝ) / 4)) / x =
          (1 / 0.693147) * (Real.log x * psi (x ^ ((1 : ℝ) / 4)) / x) := by ring
      linarith
    have hstep2 : Real.log x * psi (x ^ ((1 : ℝ) / 4)) / x ≤
        1.10556 * L₁ / r4 ^ 3 + 0.0875 * L₁ ^ 3 / x₀ + 30 * L₁ / x₀ := by
      have hmul := mul_le_mul_of_nonneg_left hu (le_of_lt hlogx_pos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hx_pos)
      have hrew : Real.log x * (1.10556 * x ^ ((1 : ℝ) / 4) +
            1.40 * ((1 : ℝ) / 4 * Real.log x) ^ 2 + 30) / x =
          1.10556 * (Real.log x / x ^ ((3 : ℝ) / 4)) +
          0.0875 * ((Real.log x) ^ 3 / x) + 30 * (Real.log x / x) := by
        have hsplit : x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) = x := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have hp3 : (0 : ℝ) < x ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
        have hx4_div : Real.log x * x ^ ((1 : ℝ) / 4) / x = Real.log x / x ^ ((3 : ℝ) / 4) := by
          rw [div_eq_div_iff hx_pos.ne' hp3.ne', mul_assoc, hsplit]
        calc Real.log x * (1.10556 * x ^ ((1 : ℝ) / 4) +
                1.40 * ((1 : ℝ) / 4 * Real.log x) ^ 2 + 30) / x
            = 1.10556 * (Real.log x * x ^ ((1 : ℝ) / 4) / x) +
              0.0875 * ((Real.log x) ^ 3 / x) + 30 * (Real.log x / x) := by ring
          _ = 1.10556 * (Real.log x / x ^ ((3 : ℝ) / 4)) +
              0.0875 * ((Real.log x) ^ 3 / x) + 30 * (Real.log x / x) := by rw [hx4_div]
      have hr34 : Real.log x / x ^ ((3 : ℝ) / 4) ≤ L₁ / r4 ^ 3 := by
        have hmon := log_div_rpow_le (α := 3 / 4) (by norm_num) hx₀_pos hx (by linarith)
        have hx0_34 : r4 ^ 3 ≤ x₀ ^ ((3 : ℝ) / 4) := by
          have h1 := pow_le_pow_left₀ (le_of_lt hr4_pos) hx0_r4 3
          have h2 : (x₀ ^ ((1 : ℝ) / 4)) ^ 3 = x₀ ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx₀_pos)]; norm_num
          linarith
        have h2 : Real.log x₀ / x₀ ^ ((3 : ℝ) / 4) ≤ L₁ / r4 ^ 3 :=
          div_le_div₀ hL1_pos.le hL1 (by positivity) hx0_34
        exact le_trans hmon h2
      have hrew2 : 1.10556 * L₁ / r4 ^ 3 + 0.0875 * L₁ ^ 3 / x₀ + 30 * L₁ / x₀ =
          1.10556 * (L₁ / r4 ^ 3) + 0.0875 * (L₁ ^ 3 / x₀) + 30 * (L₁ / x₀) := by ring
      linarith
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
  -- Assemble via theta_lower_of_psi and theta_div_log_le_pi
  have hth := theta_lower_of_psi (by linarith : 2 ≤ x)
  have hth_div : theta x / x ≥
      (0.921292 : ℝ) - 5 * L₁ / x₀
      - (1.10556 / r2 + (0.35 * L₁ ^ 2 + 30) / x₀)
      - (1.10556 / r3 ^ 2 + (0.16 * L₁ ^ 2 + 30) / x₀)
      - (1 / 0.693147) * (1.10556 * L₁ / r4 ^ 3 + 0.0875 * L₁ ^ 3 / x₀ + 30 * L₁ / x₀) := by
    have hdiv := div_le_div_of_nonneg_right hth (le_of_lt hx_pos)
    have hrew : (psi x - psi (x ^ ((1 : ℝ) / 2)) - psi (x ^ ((1 : ℝ) / 3)) -
        Real.log x / Real.log 2 * psi (x ^ ((1 : ℝ) / 4))) / x =
        psi x / x - psi (x ^ ((1 : ℝ) / 2)) / x - psi (x ^ ((1 : ℝ) / 3)) / x -
        (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) / x := by ring
    linarith
  have hmul_x := mul_le_mul_of_nonneg_right hth_div (le_of_lt hx_pos)
  rw [div_mul_cancel₀ _ hx_pos.ne'] at hmul_x
  have hdiv_log := div_le_div_of_nonneg_right hmul_x (le_of_lt hlogx_pos)
  exact le_trans hdiv_log (theta_div_log_le_pi hx1)

/-! ## Section 3: Generic pure-dyadic upper bound engine for `π(⌊x⌋₊)` -/

/-- Dyadic cut list `[x / 2^k, x / 2^(k-1), ..., x / 2, x]`. -/
noncomputable def dyadicCuts (x : ℝ) : ℕ → List ℝ
  | 0 => [x]
  | k + 1 => (x / 2 ^ (k + 1)) :: dyadicCuts x k

private lemma dyadicCuts_ne_nil (x : ℝ) (k : ℕ) : dyadicCuts x k ≠ [] := by
  cases k <;> simp [dyadicCuts]

private lemma dyadicCuts_getLast (x : ℝ) (k : ℕ) :
    (dyadicCuts x k).getLast (dyadicCuts_ne_nil x k) = x := by
  induction k with
  | zero => simp [dyadicCuts]
  | succ k ih =>
    simp only [dyadicCuts, List.getLast_cons (dyadicCuts_ne_nil x k), ih]

private lemma dyadicCuts_mem_ge {x y : ℝ} (hx : 0 ≤ x) :
    ∀ k, y ∈ dyadicCuts x k → x / 2 ^ k ≤ y := by
  intro k
  induction k with
  | zero => simp [dyadicCuts]; rintro rfl; exact le_rfl
  | succ k ih =>
    intro hy
    simp only [dyadicCuts, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact le_rfl
    · have h1 := ih hy'
      have h2 : x / 2 ^ (k + 1) ≤ x / 2 ^ k := by
        apply div_le_div_of_nonneg_left hx (by positivity)
        have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := by rw [pow_succ]; nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
        exact this
      exact le_trans h2 h1

private lemma dyadicCuts_pairwise {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (dyadicCuts x k).Pairwise (· ≤ ·) := by
  induction k with
  | zero => simp [dyadicCuts]
  | succ k ih =>
    simp only [dyadicCuts, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro y hy
    have h1 := dyadicCuts_mem_ge hx k hy
    have h2 : x / 2 ^ (k + 1) ≤ x / 2 ^ k := by
      apply div_le_div_of_nonneg_left hx (by positivity)
      rw [pow_succ]; nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
    exact le_trans h2 h1

/-- Rational upper bound for the dyadic part of `piUpperChain (x / 2^K) (dyadicCuts x (K - 1)) * log x / x`. -/
noncomputable def dyadicSumBound (L₀ E : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (L₀ / (L₀ - 0.693148)) * (1.10556 + E)
  | k + 2 =>
      let m := k + 2
      (L₀ * 0.693148 / ((L₀ - (m : ℝ) * 0.693148) * (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148))) *
        (1.10556 / 2 ^ (m - 1) + E) + dyadicSumBound L₀ E (k + 1)

private lemma dyadicSumBound_step (L₀ E : ℝ) (k : ℕ) :
    dyadicSumBound L₀ E (k + 2) =
      (L₀ * 0.693148 / ((L₀ - ((k + 2 : ℕ) : ℝ) * 0.693148) * (L₀ - ((k + 2 - 1 : ℕ) : ℝ) * 0.693148))) *
        (1.10556 / 2 ^ (k + 2 - 1) + E) + dyadicSumBound L₀ E (k + 1) := rfl

private lemma log_ratio_mono {L L₀ a b : ℝ} (hL : L₀ ≤ L) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a < L₀) :
    L / ((L - a) * (L - b)) ≤ L₀ / ((L₀ - a) * (L₀ - b)) := by
  have h1 : 0 < (L - a) * (L - b) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (L₀ - a) * (L₀ - b) := mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : L₀ * ((L - a) * (L - b)) - L * ((L₀ - a) * (L₀ - b)) =
      (L - L₀) * (L * L₀ - a * b) := by ring
  have hprod : a * b ≤ L * L₀ := by nlinarith
  nlinarith

private lemma psi_div_pow2_bound {x₀ x L₁ E : ℝ} {m : ℕ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hL0 : 2 ≤ Real.log x₀) (hL1 : Real.log x₀ ≤ L₁)
    (h1 : (2 : ℝ) ^ m ≤ x) (hE : (1.40 * L₁ ^ 2 + 30) / x₀ ≤ E) :
    psi (x / 2 ^ m) / x ≤ 1.10556 / 2 ^ m + E := by
  have hx_pos : 0 < x := by linarith
  have hge1 : 1 ≤ x / 2 ^ m := (one_le_div (by positivity)).mpr h1
  have hu := psi_upper hge1
  have hlog_le : Real.log (x / 2 ^ m) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    exact div_le_self (le_of_lt hx_pos) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hlog_nn : 0 ≤ Real.log (x / 2 ^ m) := Real.log_nonneg hge1
  have hsq_le : (Real.log (x / 2 ^ m)) ^ 2 ≤ (Real.log x) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  have hdiv := div_le_div_of_nonneg_right hu (le_of_lt hx_pos)
  have hlog2 : (Real.log x) ^ 2 / x ≤ L₁ ^ 2 / x₀ :=
    le_trans (log_sq_div_self_le hx₀ hx hL0)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hL1 2) (le_of_lt hx₀))
  have h30 : (30 : ℝ) / x ≤ 30 / x₀ := div_le_div_of_nonneg_left (by norm_num) hx₀ hx
  have hrew1 : (1.10556 * (x / 2 ^ m) + 1.40 * (Real.log (x / 2 ^ m)) ^ 2 + 30) / x =
      1.10556 / 2 ^ m + 1.40 * ((Real.log (x / 2 ^ m)) ^ 2 / x) + 30 / x := by
    field_simp
  have hrew2 : (1.40 * L₁ ^ 2 + 30) / x₀ = 1.40 * (L₁ ^ 2 / x₀) + 30 / x₀ := by ring
  have hsq_div : (Real.log (x / 2 ^ m)) ^ 2 / x ≤ (Real.log x) ^ 2 / x :=
    div_le_div_of_nonneg_right hsq_le (le_of_lt hx_pos)
  linarith

private lemma dyadic_chain_bound {x₀ x L₀ L₁ E : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hL0_le : L₀ ≤ Real.log x₀) (hL0_ge2 : 2 ≤ Real.log x₀) (hL1 : Real.log x₀ ≤ L₁)
    (hE : (1.40 * L₁ ^ 2 + 30) / x₀ ≤ E) :
    ∀ K : ℕ, 1 ≤ K → (K : ℝ) * 0.693148 < L₀ → (2 : ℝ) ^ K ≤ x →
      piUpperChain (x / 2 ^ K) (dyadicCuts x (K - 1)) * (Real.log x / x) ≤
        dyadicSumBound L₀ E K := by
  have hx_pos : 0 < x := by linarith
  have hL_ge : L₀ ≤ Real.log x := le_trans hL0_le (Real.log_le_log hx₀ hx)
  have hl2_lt : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  intro K
  induction K with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hKL h2K
    cases k with
    | zero =>
      change piUpperChain (x / 2 ^ 1) (dyadicCuts x 0) * (Real.log x / x) ≤ dyadicSumBound L₀ E 1
      simp only [pow_one, dyadicCuts, piUpperChain, dyadicSumBound]
      have hlog2 : Real.log (x / 2) = Real.log x - Real.log 2 :=
        Real.log_div hx_pos.ne' (by norm_num)
      rw [hlog2]
      have hden_pos : 0 < Real.log x - Real.log 2 := by
        push_cast at hKL; linarith
      have hL0_den : 0 < L₀ - 0.693148 := by
        push_cast at hKL; linarith
      have hfac : Real.log x / (Real.log x - Real.log 2) ≤ L₀ / (L₀ - 0.693148) := by
        have h1 : Real.log x / (Real.log x - Real.log 2) ≤ Real.log x / (Real.log x - 0.693148) := by
          apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
        have h2 : Real.log x / (Real.log x - 0.693148) ≤ L₀ / (L₀ - 0.693148) := by
          rw [div_le_div_iff₀ (by linarith) hL0_den]
          nlinarith
        exact le_trans h1 h2
      have hpsi0 := psi_div_pow2_bound (m := 0) hx₀ hx hL0_ge2 hL1 (by simp at h2K ⊢; linarith) hE
      simp only [pow_zero, div_one] at hpsi0
      have hrew : psi x / (Real.log x - Real.log 2) * (Real.log x / x) =
          (Real.log x / (Real.log x - Real.log 2)) * (psi x / x) := by ring
      rw [hrew]
      have hpsi_nn : 0 ≤ psi x / x := div_nonneg (psi_nonneg x) (le_of_lt hx_pos)
      have hL_nn : 0 ≤ L₀ / (L₀ - 0.693148) := div_nonneg (by linarith) (le_of_lt hL0_den)
      calc (Real.log x / (Real.log x - Real.log 2)) * (psi x / x)
          ≤ (L₀ / (L₀ - 0.693148)) * (psi x / x) := mul_le_mul_of_nonneg_right hfac hpsi_nn
        _ ≤ (L₀ / (L₀ - 0.693148)) * (1.10556 + E) := mul_le_mul_of_nonneg_left hpsi0 hL_nn
    | succ k' =>
      set m := k' + 2
      have hcuts : dyadicCuts x (m - 1) = (x / 2 ^ (m - 1)) :: dyadicCuts x (m - 2) := by
        show dyadicCuts x (k' + 1) = (x / 2 ^ (k' + 1)) :: dyadicCuts x k'
        rfl
      have hchain : piUpperChain (x / 2 ^ m) (dyadicCuts x (m - 1)) =
          psi (x / 2 ^ (m - 1)) * (1 / Real.log (x / 2 ^ m) - 1 / Real.log (x / 2 ^ (m - 1))) +
          piUpperChain (x / 2 ^ (m - 1)) (dyadicCuts x (m - 2)) := by
        rw [hcuts]
        cases hrest : dyadicCuts x (m - 2) with
        | nil => exact absurd hrest (dyadicCuts_ne_nil x (m - 2))
        | cons a rest => rfl
      change piUpperChain (x / 2 ^ m) (dyadicCuts x (m - 1)) * (Real.log x / x) ≤ dyadicSumBound L₀ E m
      rw [hchain, add_mul]
      have hih_KL : ((k' + 1 : ℕ) : ℝ) * 0.693148 < L₀ := by
        have : ((k' + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show k' + 1 < m by omega)
        nlinarith
      have hih_2K : (2 : ℝ) ^ (k' + 1) ≤ x := by
        have h1 : (2 : ℝ) ^ (k' + 1) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hih := ih (by omega) hih_KL hih_2K
      have hstep : psi (x / 2 ^ (m - 1)) *
            (1 / Real.log (x / 2 ^ m) - 1 / Real.log (x / 2 ^ (m - 1))) * (Real.log x / x) ≤
          (L₀ * 0.693148 / ((L₀ - (m : ℝ) * 0.693148) * (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148))) *
            (1.10556 / 2 ^ (m - 1) + E) := by
        have hl_m : Real.log (x / 2 ^ m) = Real.log x - (m : ℝ) * Real.log 2 := by
          rw [Real.log_div hx_pos.ne' (by positivity), Real.log_pow]
        have hl_m1 : Real.log (x / 2 ^ (m - 1)) = Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [Real.log_div hx_pos.ne' (by positivity), Real.log_pow]
        rw [hl_m, hl_m1]
        have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : 1 ≤ m := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
        have hda_pos : 0 < Real.log x - (m : ℝ) * Real.log 2 := by
          have : (m : ℝ) * Real.log 2 < (m : ℝ) * 0.693148 :=
            mul_lt_mul_of_pos_left hl2_lt (by positivity)
          linarith
        have hdb_pos : 0 < Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2 := by rw [hm_sub]; nlinarith
        have hdiff_eq : 1 / (Real.log x - (m : ℝ) * Real.log 2) -
            1 / (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2) =
            Real.log 2 / ((Real.log x - (m : ℝ) * Real.log 2) *
              (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2)) := by
          have hsub_eq : (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2) -
              (Real.log x - (m : ℝ) * Real.log 2) = Real.log 2 := by
            rw [hm_sub]; ring
          rw [div_sub_div _ _ hda_pos.ne' hdb_pos.ne', one_mul, mul_one, hsub_eq]
        rw [hdiff_eq]
        have hrew : psi (x / 2 ^ (m - 1)) *
            (Real.log 2 / ((Real.log x - (m : ℝ) * Real.log 2) *
              (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2))) * (Real.log x / x) =
            (Real.log x * Real.log 2 / ((Real.log x - (m : ℝ) * Real.log 2) *
              (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2))) *
            (psi (x / 2 ^ (m - 1)) / x) := by ring
        rw [hrew]
        have hL0_pos : 0 < L₀ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg m) (by norm_num)) hKL
        have hda0_pos : 0 < L₀ - (m : ℝ) * 0.693148 := sub_pos.mpr hKL
        have hdb0_pos : 0 < L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148 := by rw [hm_sub]; linarith [hKL]
        have hda_x : 0 < Real.log x - (m : ℝ) * 0.693148 := by linarith [hL_ge, hKL]
        have hdb_x : 0 < Real.log x - ((m - 1 : ℕ) : ℝ) * 0.693148 := by rw [hm_sub]; linarith [hL_ge, hKL]
        have hfac1 : Real.log x * Real.log 2 / ((Real.log x - (m : ℝ) * Real.log 2) *
              (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2)) ≤
            Real.log x * 0.693148 / ((Real.log x - (m : ℝ) * 0.693148) *
              (Real.log x - ((m - 1 : ℕ) : ℝ) * 0.693148)) := by
          have hlogx_nn : 0 ≤ Real.log x := by linarith [hL_ge, hL0_pos]
          have hnum : Real.log x * Real.log 2 ≤ Real.log x * 0.693148 :=
            mul_le_mul_of_nonneg_left (le_of_lt hl2_lt) hlogx_nn
          have hden : (Real.log x - (m : ℝ) * 0.693148) *
                (Real.log x - ((m - 1 : ℕ) : ℝ) * 0.693148) ≤
              (Real.log x - (m : ℝ) * Real.log 2) *
                (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2) := by
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg (m - 1)
            apply mul_le_mul
            · have := mul_le_mul_of_nonneg_left (le_of_lt hl2_lt) hm_nn; linarith
            · have := mul_le_mul_of_nonneg_left (le_of_lt hl2_lt) hm1_nn; linarith
            · exact le_of_lt hdb_x
            · exact le_of_lt hda_pos
          exact div_le_div₀ (mul_nonneg hlogx_nn (by norm_num)) hnum (mul_pos hda_x hdb_x) hden
        have hfac2 : Real.log x * 0.693148 / ((Real.log x - (m : ℝ) * 0.693148) *
              (Real.log x - ((m - 1 : ℕ) : ℝ) * 0.693148)) ≤
            L₀ * 0.693148 / ((L₀ - (m : ℝ) * 0.693148) *
              (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148)) := by
          have hb_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * 0.693148 :=
            mul_nonneg (Nat.cast_nonneg _) (by norm_num)
          have hba : ((m - 1 : ℕ) : ℝ) * 0.693148 ≤ (m : ℝ) * 0.693148 := by
            rw [hm_sub]; linarith
          have hmono := log_ratio_mono (L := Real.log x) (L₀ := L₀)
            (a := (m : ℝ) * 0.693148) (b := ((m - 1 : ℕ) : ℝ) * 0.693148)
            hL_ge hb_nn hba hKL
          have hmul := mul_le_mul_of_nonneg_right hmono (by norm_num : (0 : ℝ) ≤ 0.693148)
          have hl : Real.log x / ((Real.log x - (m : ℝ) * 0.693148) *
                (Real.log x - ((m - 1 : ℕ) : ℝ) * 0.693148)) * 0.693148 =
              Real.log x * 0.693148 / ((Real.log x - (m : ℝ) * 0.693148) *
                (Real.log x - ((m - 1 : ℕ) : ℝ) * 0.693148)) := by ring
          have hr : L₀ / ((L₀ - (m : ℝ) * 0.693148) *
                (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148)) * 0.693148 =
              L₀ * 0.693148 / ((L₀ - (m : ℝ) * 0.693148) *
                (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148)) := by ring
          linarith [hmul, hl, hr]
        have hpsi_bd : psi (x / 2 ^ (m - 1)) / x ≤ 1.10556 / 2 ^ (m - 1) + E :=
          psi_div_pow2_bound (m := m - 1) hx₀ hx hL0_ge2 hL1 (by simpa [m] using hih_2K) hE
        have hpsi_nn : 0 ≤ psi (x / 2 ^ (m - 1)) / x := div_nonneg (psi_nonneg _) (le_of_lt hx_pos)
        have hfac_nn : 0 ≤ L₀ * 0.693148 / ((L₀ - (m : ℝ) * 0.693148) *
            (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148)) :=
          div_nonneg (mul_nonneg (le_of_lt hL0_pos) (by norm_num)) (mul_pos hda0_pos hdb0_pos).le
        calc (Real.log x * Real.log 2 / ((Real.log x - (m : ℝ) * Real.log 2) *
                (Real.log x - ((m - 1 : ℕ) : ℝ) * Real.log 2))) *
              (psi (x / 2 ^ (m - 1)) / x)
            ≤ (L₀ * 0.693148 / ((L₀ - (m : ℝ) * 0.693148) *
                (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148))) *
              (psi (x / 2 ^ (m - 1)) / x) :=
              mul_le_mul_of_nonneg_right (le_trans hfac1 hfac2) hpsi_nn
          _ ≤ (L₀ * 0.693148 / ((L₀ - (m : ℝ) * 0.693148) *
                (L₀ - ((m - 1 : ℕ) : ℝ) * 0.693148))) *
              (1.10556 / 2 ^ (m - 1) + E) :=
              mul_le_mul_of_nonneg_left hpsi_bd hfac_nn
      rw [show dyadicSumBound L₀ E m = dyadicSumBound L₀ E (k' + 2) from rfl, dyadicSumBound_step]
      exact add_le_add hstep hih

/-- Generic pure-dyadic upper bound on `π(⌊x⌋₊)` for all `x ≥ x₀`. -/
private lemma pi_upper_dyadic_generic {x₀ x L₀ L₁ r2 E : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hx₀ : 4 ≤ x₀) (hx : x₀ ≤ x)
    (hL0_le : L₀ ≤ Real.log x₀) (hL0_ge2 : 2 ≤ Real.log x₀) (hL1 : Real.log x₀ ≤ L₁)
    (hr2_pos : 0 < r2) (hr2 : r2 ^ 2 ≤ x₀)
    (hKL : (K : ℝ) * 0.693148 < L₀)
    (h2K : (2 : ℝ) ^ (2 * K) ≤ x₀)
    (hE : (1.40 * L₁ ^ 2 + 30) / x₀ ≤ E) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      (L₁ / r2 + (1.10556 / 2 ^ K + E) + dyadicSumBound L₀ E K) * (x / Real.log x) := by
  have hx₀_pos : 0 < x₀ := by linarith
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hu_gt1 : 1 < x ^ ((1 : ℝ) / 2) := Real.one_lt_rpow hx1 (by norm_num)
  have hu_le_cut : x ^ ((1 : ℝ) / 2) ≤ x / 2 ^ K := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (x ^ ((1 : ℝ) / 2) * 2 ^ K) ^ 2 ≤ x ^ 2 := by
      have hrx : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]; norm_num
      have h22 : ((2 : ℝ) ^ K) ^ 2 = (2 : ℝ) ^ (2 * K) := by rw [← pow_mul]; ring_nf
      rw [mul_pow, hrx, h22]
      nlinarith
    have hnn1 : 0 ≤ x ^ ((1 : ℝ) / 2) * 2 ^ K := by positivity
    nlinarith [sq_nonneg (x - x ^ ((1 : ℝ) / 2) * 2 ^ K)]
  have hsort : (x ^ ((1 : ℝ) / 2) :: dyadicCuts x K).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun y hy => le_trans hu_le_cut (dyadicCuts_mem_ge (le_of_lt hx_pos) K hy),
      dyadicCuts_pairwise (le_of_lt hx_pos) K⟩
  have hlast : (x ^ ((1 : ℝ) / 2) :: dyadicCuts x K).getLast (List.cons_ne_nil _ _) = x := by
    rw [List.getLast_cons (dyadicCuts_ne_nil x K), dyadicCuts_getLast]
  have hpi := pi_upper_of_cuts hu_gt1 (dyadicCuts_ne_nil x K) hsort
  rw [hlast] at hpi
  -- Multiply by log x / x
  have hmul : (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log x / x) ≤
      (x ^ ((1 : ℝ) / 2) + piUpperChain (x ^ ((1 : ℝ) / 2)) (dyadicCuts x K)) *
        (Real.log x / x) :=
    mul_le_mul_of_nonneg_right hpi (by positivity)
  -- Unfold first step of piUpperChain from x^(1/2) to x/2^K
  have hcuts_K : dyadicCuts x K = (x / 2 ^ K) :: dyadicCuts x (K - 1) := by
    cases K with
    | zero => omega
    | succ k => rfl
  have hchain0 : piUpperChain (x ^ ((1 : ℝ) / 2)) (dyadicCuts x K) =
      psi (x / 2 ^ K) * (1 / Real.log (x ^ ((1 : ℝ) / 2)) - 1 / Real.log (x / 2 ^ K)) +
      piUpperChain (x / 2 ^ K) (dyadicCuts x (K - 1)) := by
    rw [hcuts_K]
    cases hrest : dyadicCuts x (K - 1) with
    | nil => exact absurd hrest (dyadicCuts_ne_nil x (K - 1))
    | cons a rest => rfl
  rw [hchain0] at hmul
  -- Term 0: x^(1/2) * (log x / x) = log x / x^(1/2) ≤ L₁ / r2
  have ht0 : x ^ ((1 : ℝ) / 2) * (Real.log x / x) ≤ L₁ / r2 := by
    have hsplit : x ^ ((1 : ℝ) / 2) * (Real.log x / x) = Real.log x / x ^ ((1 : ℝ) / 2) := by
      have h2 : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hp : (0 : ℝ) < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx_pos _
      rw [mul_div_assoc', div_eq_div_iff hx_pos.ne' hp.ne']
      calc x ^ ((1 : ℝ) / 2) * Real.log x * x ^ ((1 : ℝ) / 2)
          = Real.log x * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) := by ring
        _ = Real.log x * x := by rw [h2]
    rw [hsplit]
    have hmon := log_div_rpow_le (α := 1 / 2) (by norm_num) hx₀_pos hx (by linarith)
    have hr2_le : r2 ≤ x₀ ^ ((1 : ℝ) / 2) := by
      have := rpow_ge_of_pow_le (n := 2) (by decide) (le_of_lt hr2_pos) (le_of_lt hx₀_pos) hr2
      norm_num at this; exact this
    exact le_trans hmon (div_le_div₀ (by linarith) hL1 hr2_pos hr2_le)
  -- Term 1: psi(x / 2^K) * (2/L - 1/(L - K log 2)) * (L / x) ≤ 1.10556 / 2^K + E
  have h2K_le_x : (2 : ℝ) ^ K ≤ x := by
    have : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (2 * K) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have ht1 : psi (x / 2 ^ K) * (1 / Real.log (x ^ ((1 : ℝ) / 2)) - 1 / Real.log (x / 2 ^ K)) *
      (Real.log x / x) ≤ 1.10556 / 2 ^ K + E := by
    have hl_half : Real.log (x ^ ((1 : ℝ) / 2)) = Real.log x / 2 := by
      rw [Real.log_rpow hx_pos]; ring
    have hl_cut : Real.log (x / 2 ^ K) = Real.log x - (K : ℝ) * Real.log 2 := by
      rw [Real.log_div hx_pos.ne' (by positivity), Real.log_pow]
    have hcut_pos : 0 < Real.log x - (K : ℝ) * Real.log 2 := by
      have hl2_lt : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hL_ge : L₀ ≤ Real.log x := le_trans hL0_le (Real.log_le_log hx₀_pos hx)
      have : (K : ℝ) * Real.log 2 < (K : ℝ) * 0.693148 :=
        mul_lt_mul_of_pos_left hl2_lt (by positivity)
      linarith
    have hkl_nn : 0 ≤ (K : ℝ) * Real.log 2 := by positivity
    have hfac_le : (1 / Real.log (x ^ ((1 : ℝ) / 2)) - 1 / Real.log (x / 2 ^ K)) * Real.log x ≤ 1 := by
      rw [hl_half, hl_cut]
      have hge1 : 1 ≤ Real.log x / (Real.log x - (K : ℝ) * Real.log 2) :=
        (one_le_div hcut_pos).mpr (by linarith)
      have hrew : (1 / (Real.log x / 2) - 1 / (Real.log x - (K : ℝ) * Real.log 2)) * Real.log x =
          2 - Real.log x / (Real.log x - (K : ℝ) * Real.log 2) := by
        field_simp
      linarith
    have hrew : psi (x / 2 ^ K) * (1 / Real.log (x ^ ((1 : ℝ) / 2)) - 1 / Real.log (x / 2 ^ K)) *
        (Real.log x / x) =
        (psi (x / 2 ^ K) / x) *
          ((1 / Real.log (x ^ ((1 : ℝ) / 2)) - 1 / Real.log (x / 2 ^ K)) * Real.log x) := by ring
    rw [hrew]
    have hpsi_bd := psi_div_pow2_bound (m := K) hx₀_pos hx hL0_ge2 hL1 h2K_le_x hE
    have hpsi_nn : 0 ≤ psi (x / 2 ^ K) / x := div_nonneg (psi_nonneg _) (le_of_lt hx_pos)
    calc (psi (x / 2 ^ K) / x) *
          ((1 / Real.log (x ^ ((1 : ℝ) / 2)) - 1 / Real.log (x / 2 ^ K)) * Real.log x)
        ≤ (psi (x / 2 ^ K) / x) * 1 := mul_le_mul_of_nonneg_left hfac_le hpsi_nn
      _ = psi (x / 2 ^ K) / x := mul_one _
      _ ≤ 1.10556 / 2 ^ K + E := hpsi_bd
  -- Term 2: dyadic chain
  have ht2 := dyadic_chain_bound hx₀_pos hx hL0_le hL0_ge2 hL1 hE K hK hKL h2K_le_x
  have hcomb : (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log x / x) ≤
      L₁ / r2 + (1.10556 / 2 ^ K + E) + dyadicSumBound L₀ E K := by
    linarith
  have hmul_back := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ x / Real.log x by positivity)
  have hcancel : (Nat.primeCounting ⌊x⌋₊ : ℝ) * (Real.log x / x) * (x / Real.log x) =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    field_simp
  linarith

/-! ## Section 4: Five exported prime-counting bounds -/

private lemma log_524288_bounds :
    (13.169 : ℝ) ≤ Real.log 524288 ∧ Real.log 524288 ≤ (13.170 : ℝ) := by
  have h524 : (524288 : ℝ) = (2 : ℝ) ^ 19 := by norm_num
  rw [h524, Real.log_pow]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  constructor <;> norm_num at * <;> linarith

private lemma log_1e8_bounds :
    (18.420 : ℝ) ≤ Real.log 100000000 ∧ Real.log 100000000 ≤ (18.421 : ℝ) := by
  have h1e8 : (100000000 : ℝ) = (2 : ℝ) ^ 8 * (5 : ℝ) ^ 8 := by norm_num
  rw [h1e8, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  constructor <;> norm_num at * <;> linarith

/-- Elementary lower bound `0.916 * x / log x ≤ π(⌊x⌋₊)` for all `x ≥ 524,288`. -/
theorem pi_lower_524288 {x : ℝ} (hx : (524288 : ℝ) ≤ x) :
    (916 / 1000 : ℝ) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_524288_bounds
  have h := pi_lower_generic (x₀ := 524288) (x := x) (L₁ := 13.170) (r2 := 724) (r3 := 80) (r4 := 26)
    (by norm_num) hx (by linarith) hhi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hcoef : (916 / 1000 : ℝ) ≤
      (0.921292 : ℝ) - 5 * 13.170 / 524288
      - (1.10556 / 724 + (0.35 * 13.170 ^ 2 + 30) / 524288)
      - (1.10556 / 80 ^ 2 + (0.16 * 13.170 ^ 2 + 30) / 524288)
      - (1 / 0.693147) * (1.10556 * 13.170 / 26 ^ 3 + 0.0875 * 13.170 ^ 3 / 524288 +
          30 * 13.170 / 524288) := by norm_num
  have hpos : 0 ≤ x / Real.log x := div_nonneg (by linarith) (le_of_lt (Real.log_pos (by linarith)))
  have hmul := mul_le_mul_of_nonneg_right hcoef hpos
  have hrew : ∀ a : ℝ, a * (x / Real.log x) = a * x / Real.log x := fun a => by ring
  rw [hrew, hrew] at hmul
  exact le_trans hmul h

/-- Elementary upper bound `π(⌊x⌋₊) ≤ 1.268 * x / log x` for all `x ≥ 524,288`. -/
theorem pi_upper_524288 {x : ℝ} (hx : (524288 : ℝ) ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1268 / 1000 : ℝ) * x / Real.log x := by
  obtain ⟨hlo, hhi⟩ := log_524288_bounds
  have h := pi_upper_dyadic_generic (x₀ := 524288) (x := x) (L₀ := 13.169) (L₁ := 13.170)
    (r2 := 724) (E := 6 / 10000) (K := 9)
    (by decide) (by norm_num) hx hlo (by linarith) hhi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hcoef : (13.170 : ℝ) / 724 + (1.10556 / 2 ^ 9 + 6 / 10000) +
      dyadicSumBound 13.169 (6 / 10000) 9 ≤ 1268 / 1000 := by
    simp only [dyadicSumBound]
    norm_num
  have hpos : 0 ≤ x / Real.log x := div_nonneg (by linarith) (le_of_lt (Real.log_pos (by linarith)))
  have hmul := mul_le_mul_of_nonneg_right hcoef hpos
  have hrew : (1268 / 1000 : ℝ) * (x / Real.log x) = (1268 / 1000 : ℝ) * x / Real.log x := by ring
  linarith

/-- Elementary lower bound `0.921 * x / log x ≤ π(⌊x⌋₊)` for all `x ≥ 10^8`. -/
theorem pi_lower_1e8 {x : ℝ} (hx : (100000000 : ℝ) ≤ x) :
    (921 / 1000 : ℝ) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_1e8_bounds
  have h := pi_lower_generic (x₀ := 100000000) (x := x) (L₁ := 18.421) (r2 := 10000) (r3 := 464) (r4 := 100)
    (by norm_num) hx (by linarith) hhi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hcoef : (921 / 1000 : ℝ) ≤
      (0.921292 : ℝ) - 5 * 18.421 / 100000000
      - (1.10556 / 10000 + (0.35 * 18.421 ^ 2 + 30) / 100000000)
      - (1.10556 / 464 ^ 2 + (0.16 * 18.421 ^ 2 + 30) / 100000000)
      - (1 / 0.693147) * (1.10556 * 18.421 / 100 ^ 3 + 0.0875 * 18.421 ^ 3 / 100000000 +
          30 * 18.421 / 100000000) := by norm_num
  have hpos : 0 ≤ x / Real.log x := div_nonneg (by linarith) (le_of_lt (Real.log_pos (by linarith)))
  have hmul := mul_le_mul_of_nonneg_right hcoef hpos
  have hrew : ∀ a : ℝ, a * (x / Real.log x) = a * x / Real.log x := fun a => by ring
  rw [hrew, hrew] at hmul
  exact le_trans hmul h

/-- Elementary upper bound `π(⌊x⌋₊) ≤ 1.203 * x / log x` for all `x ≥ 10^8`. -/
theorem pi_upper_1e8 {x : ℝ} (hx : (100000000 : ℝ) ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1203 / 1000 : ℝ) * x / Real.log x := by
  obtain ⟨hlo, hhi⟩ := log_1e8_bounds
  have h := pi_upper_dyadic_generic (x₀ := 100000000) (x := x) (L₀ := 18.420) (L₁ := 18.421)
    (r2 := 10000) (E := 1 / 100000) (K := 12)
    (by decide) (by norm_num) hx hlo (by linarith) hhi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hcoef : (18.421 : ℝ) / 10000 + (1.10556 / 2 ^ 12 + 1 / 100000) +
      dyadicSumBound 18.420 (1 / 100000) 12 ≤ 1203 / 1000 := by
    simp only [dyadicSumBound]
    norm_num
  have hpos : 0 ≤ x / Real.log x := div_nonneg (by linarith) (le_of_lt (Real.log_pos (by linarith)))
  have hmul := mul_le_mul_of_nonneg_right hcoef hpos
  have hrew : (1203 / 1000 : ℝ) * (x / Real.log x) = (1203 / 1000 : ℝ) * x / Real.log x := by ring
  linarith

/-- Elementary upper bound `π(⌊x⌋₊) ≤ 1.122 * x / log x` for all `x ≥ e^100`. -/
theorem pi_upper_exp100 {x : ℝ} (hx : Real.exp 100 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1122 / 1000 : ℝ) * x / Real.log x := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he100 : (2.7 : ℝ) ^ 100 < Real.exp 100 := by
    have hpow := pow_lt_pow_left₀ he1 (by norm_num) (show 100 ≠ 0 by decide)
    rwa [← Real.exp_nat_mul, mul_one] at hpow
  have hx0_big : (10 : ℝ) ^ 40 ≤ Real.exp 100 := by
    have hnum : (10 : ℝ) ^ 40 < (2.7 : ℝ) ^ 100 := by norm_num
    linarith
  have hr2 : ((10 : ℝ) ^ 20) ^ 2 ≤ Real.exp 100 := by
    have : ((10 : ℝ) ^ 20) ^ 2 = (10 : ℝ) ^ 40 := by norm_num
    linarith
  have hE : (1.40 * (100 : ℝ) ^ 2 + 30) / Real.exp 100 ≤ 1 / 1000000 := by
    rw [div_le_iff₀ (Real.exp_pos 100)]
    linarith
  have h2_28 : (2 : ℝ) ^ (2 * 14) ≤ Real.exp 100 := by
    have hnum : (2 : ℝ) ^ (2 * 14) ≤ (10 : ℝ) ^ 40 := by norm_num
    linarith
  have h := pi_upper_dyadic_generic (x₀ := Real.exp 100) (x := x) (L₀ := 100) (L₁ := 100)
    (r2 := (10 : ℝ) ^ 20) (E := 1 / 1000000) (K := 14)
    (by decide) (by linarith) hx (by rw [Real.log_exp]) (by rw [Real.log_exp]; norm_num)
    (by rw [Real.log_exp]) (by positivity) hr2 (by norm_num) h2_28 hE
  have hcoef : (100 : ℝ) / (10 : ℝ) ^ 20 + (1.10556 / 2 ^ 14 + 1 / 1000000) +
      dyadicSumBound 100 (1 / 1000000) 14 ≤ 1122 / 1000 := by
    simp only [dyadicSumBound]
    norm_num
  have hpos : 0 ≤ x / Real.log x := div_nonneg (by linarith) (le_of_lt (Real.log_pos (by linarith)))
  have hmul := mul_le_mul_of_nonneg_right hcoef hpos
  have hrew : (1122 / 1000 : ℝ) * (x / Real.log x) = (1122 / 1000 : ℝ) * x / Real.log x := by ring
  linarith

end GcdOmegaGraphChromaticNumber.Chebyshev
