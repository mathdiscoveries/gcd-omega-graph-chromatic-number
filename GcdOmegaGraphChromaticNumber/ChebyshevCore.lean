/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.Elementary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Elementary Chebyshev (1852) prime-counting engine (0 external hypotheses, 0 integrals)

Proves from first principles using only `Real.log_le_sub_one_of_pos`, Mathlib's
`ArithmeticFunction.vonMangoldt_sum`, and Mathlib's 9-digit bounds on `log 2, log 3, log 5, e`:
1. Zero-integral Stirling bounds on `T(n) = ∑_{k=1}^n log k`
2. `T(n) = ∑_{m=1}^n ψ(n / m)`
3. Chebyshev's 30-identity `S(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)` and exact Abel
   summation bounds `ψ(x) - ψ(x/6) ≤ S(x) ≤ ψ(x)`
4. Explicit bounds:
   - `ψ(x) ≥ 0.92129 x - 5 log x + 5.8` for all `x ≥ 30`
   - `ψ(x) ≤ 1.10556 x + 1.40 (log x)^2 + 30` for all `x ≥ 1`
5. Explicit `θ(x)` lower bound from `ψ(x)` via `k = 2, k = 3, k ≥ 4` prime powers
6. Finite-cut telescoping upper bound on `π(⌊x⌋₊)` (zero integrals!).

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.Chebyshev

open ArithmeticFunction

/-! ## Section 1: Elementary zero-integral Stirling bounds on `T(n) = ∑_{k=1}^n log k` -/

/-- `T(n) = ∑_{k=1}^n log k`. -/
noncomputable def logFact (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)

lemma logFact_zero : logFact 0 = 0 := by simp [logFact]

lemma logFact_one : logFact 1 = 0 := by simp [logFact]

lemma logFact_succ (n : ℕ) : logFact (n + 1) = logFact n + Real.log ((n + 1 : ℕ) : ℝ) := by
  unfold logFact
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

private lemma stirling_step_lower (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) - 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hratio_pos : 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
  have hlog := Real.log_le_sub_one_of_pos hratio_pos
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
  have hmul : ((k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hk1_pos)
  have hrhs : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
    push_cast; field_simp; ring
  rw [hrhs] at hmul
  push_cast at hmul ⊢
  linarith

private lemma stirling_step_upper (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) - 1 ≤
      Real.log ((k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hratio_pos : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hk1_pos hk_pos
  have hlog := Real.log_le_sub_one_of_pos hratio_pos
  rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
  have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤
      (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hk_pos)
  have hrhs : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
    push_cast; field_simp; ring
  rw [hrhs] at hmul
  push_cast at hmul ⊢
  linarith

lemma logFact_bounds_nat (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ logFact n ∧
    logFact n ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [logFact_one]
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨hlo, hhi⟩ := ih hm1
      rw [logFact_succ]
      have hs_lo := stirling_step_lower m hm1
      have hs_hi := stirling_step_upper m hm1
      push_cast at hs_lo hs_hi ⊢
      constructor <;> linarith

lemma logFact_bounds_real {t : ℝ} (ht : 1 ≤ t) :
    t * Real.log t - t + 1 - Real.log t ≤ logFact ⌊t⌋₊ ∧
    logFact ⌊t⌋₊ ≤ t * Real.log t - t + 1 + Real.log t := by
  set n := ⌊t⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have ht_pos : (0 : ℝ) < t := by linarith
  have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht_lt_n1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  obtain ⟨hlo_n, hhi_n⟩ := logFact_bounds_nat n hn1
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlog_t_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlog_n_le_t : Real.log (n : ℝ) ≤ Real.log t := Real.log_le_log hn_pos hn_le_t
  -- (t log t - t) - (n log n - n) ≥ 0
  have hdiff_nonneg : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ t * Real.log t - t := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos ht_pos)
    rw [Real.log_div hn_pos.ne' ht_pos.ne'] at hlog
    have hmul : t * (Real.log (n : ℝ) - Real.log t) ≤ t * ((n : ℝ) / t - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt ht_pos)
    have hrhs : t * ((n : ℝ) / t - 1) = (n : ℝ) - t := by field_simp
    rw [hrhs] at hmul
    have hprod : 0 ≤ (t - (n : ℝ)) * Real.log (n : ℝ) := mul_nonneg (by linarith) hlog_n_nonneg
    linarith
  -- (t log t - t) - (n log n - n) ≤ log t
  have hdiff_le : t * Real.log t - t - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) ≤ Real.log t := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht_pos hn_pos)
    rw [Real.log_div ht_pos.ne' hn_pos.ne'] at hlog
    have hmul : (n : ℝ) * (Real.log t - Real.log (n : ℝ)) ≤ (n : ℝ) * (t / (n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hn_pos)
    have hrhs : (n : ℝ) * (t / (n : ℝ) - 1) = t - (n : ℝ) := by field_simp
    rw [hrhs] at hmul
    have hprod : (t - (n : ℝ)) * Real.log t ≤ 1 * Real.log t :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_t_nonneg
    linarith
  constructor <;> linarith

/-! ## Section 2: Chebyshev `ψ(x)`, `θ(x)`, and `T(n) = ∑_{m=1}^n ψ(n/m)` -/

/-- Chebyshev's second function `ψ(x) = ∑_{1 ≤ k ≤ x} Λ(k)`. -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k

/-- Chebyshev's first function `θ(x) = ∑_{p ≤ x, p prime} log p`. -/
noncomputable def theta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x :=
  Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)

lemma psi_mono {x y : ℝ} (hxy : x ≤ y) : psi x ≤ psi y := by
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, le_trans hk.2 (Nat.floor_mono hxy)⟩
  · intro _ _ _; exact vonMangoldt_nonneg

lemma psi_floor (x : ℝ) : psi (⌊x⌋₊ : ℝ) = psi x := by
  unfold psi; rw [Nat.floor_natCast]

lemma psi_zero_of_lt_one {x : ℝ} (hx : x < 1) : psi x = 0 := by
  unfold psi
  have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [h0]

lemma theta_nonneg (x : ℝ) : 0 ≤ theta x :=
  Finset.sum_nonneg (fun p hp => Real.log_nonneg (by
    have hpr := (Finset.mem_filter.mp hp).2
    exact_mod_cast hpr.one_le))

lemma theta_le_psi (x : ℝ) : theta x ≤ psi x := by
  unfold theta psi
  have hsub : (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_Icc]
    exact ⟨hp.2.one_le, by omega⟩
  calc ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)
      = ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Λ p := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)

lemma floor_nat_div (n m : ℕ) : ⌊(n : ℝ) / (m : ℝ)⌋₊ = n / m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor
    · rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self n m
    · rw [div_lt_iff₀ hm_pos]
      have := Nat.lt_div_mul_add (Nat.pos_of_ne_zero hm) (a := n)
      exact_mod_cast (by linarith : n < (n / m + 1) * m)

lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor
    · rw [le_div_iff₀ hd_r]
      have h1 : ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      linarith
    · rw [div_lt_iff₀ hd_r]
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / d + 1) * d := by
        have hlt := Nat.lt_div_mul_add (a := ⌊x⌋₊) hd_pos
        rw [Nat.add_mul, one_mul]; omega
      have h2r : ((⌊x⌋₊ : ℝ) + 1) ≤ ((⌊x⌋₊ / d : ℕ) + 1 : ℝ) * (d : ℝ) := by exact_mod_cast h2
      linarith

/-- Fundamental identity `T(n) = ∑_{m=1}^n ψ(n / m)` via `vonMangoldt_sum`. -/
lemma logFact_eq_sum_psi (n : ℕ) :
    logFact n = ∑ m ∈ Finset.Icc 1 n, psi ((n : ℝ) / (m : ℝ)) := by
  unfold logFact psi
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
    apply Finset.sum_congr rfl
    intro k _
    exact vonMangoldt_sum.symm
  rw [h1]
  trans ∑ p ∈ (Finset.Icc 1 n).sigma (fun k => k.divisors), Λ p.2
  · rw [Finset.sum_sigma']
  symm
  trans ∑ p ∈ (Finset.Icc 1 n).sigma (fun m => Finset.Icc 1 ⌊(n : ℝ) / (m : ℝ)⌋₊), Λ p.2
  · rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hk1, hkn⟩, hd_dvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hkd_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    have hkd_le : k / d ≤ n := le_trans (Nat.div_le_self k d) hkn
    rw [floor_nat_div]
    refine ⟨⟨hkd_pos, hkd_le⟩, hd_pos, ?_⟩
    rw [Nat.le_div_iff_mul_le hkd_pos, Nat.mul_comm]
    calc (k / d) * d = k := Nat.div_mul_cancel hd_dvd
      _ ≤ n := hkn
  · intro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hq, rfl⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have hk_eq : k₁ = k₂ := by
      rw [← Nat.div_mul_cancel hp₁.2.1, ← Nat.div_mul_cancel hp₂.2.1, hq]
    subst hk_eq; rfl
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rw [floor_nat_div] at hp
    rcases hp with ⟨⟨hm1, hmn⟩, hd1, hd_le⟩
    have hmd_le : m * d ≤ n := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hd_le
      rwa [Nat.mul_comm] at this
    have hmd_pos : 1 ≤ m * d := Nat.mul_pos hm1 hd1
    refine ⟨⟨m * d, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hmd_pos, hmd_le⟩, dvd_mul_left d m, by omega⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Nat.mul_div_cancel m (by omega)
  · intro _ _; rfl

/-! ## Section 3: Chebyshev's 30-identity and exact Abel summation -/

/-- Chebyshev's 30-combination `S(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)`. -/
noncomputable def chebS (x : ℝ) : ℝ :=
  logFact ⌊x⌋₊ - logFact ⌊x / 2⌋₊ - logFact ⌊x / 3⌋₊ - logFact ⌊x / 5⌋₊ + logFact ⌊x / 30⌋₊

def mu30 (m : ℕ) : ℤ :=
  1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

def M30 (m : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 m, mu30 j

private lemma mu30_add_30 (m : ℕ) : mu30 (m + 30) = mu30 m := by
  unfold mu30
  have h2 : 2 ∣ (m + 30) ↔ 2 ∣ m := by omega
  have h3 : 3 ∣ (m + 30) ↔ 3 ∣ m := by omega
  have h5 : 5 ∣ (m + 30) ↔ 5 ∣ m := by omega
  have h30 : 30 ∣ (m + 30) ↔ 30 ∣ m := by omega
  simp only [h2, h3, h5, h30]

private lemma M30_30 : M30 30 = 0 := by decide

private lemma M30_add_30 (m : ℕ) : M30 (m + 30) = M30 m := by
  induction m with
  | zero => exact M30_30
  | succ m ih =>
    unfold M30 at ih ⊢
    have h1 : Finset.Icc 1 (m + 1 + 30) = insert (m + 1 + 30) (Finset.Icc 1 (m + 30)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, mu30_add_30]

private lemma M30_mod_30 (m : ℕ) : M30 m = M30 (m % 30) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < 30
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : m = (m - 30) + 30 := by omega
      rw [hsub, M30_add_30, ih (m - 30) (by omega), Nat.add_mod_right]

private lemma M30_bounds_small : ∀ r < 30, (0 : ℤ) ≤ M30 r ∧ M30 r ≤ 1 := by decide

private lemma M30_bounds (m : ℕ) : (0 : ℤ) ≤ M30 m ∧ M30 m ≤ 1 := by
  rw [M30_mod_30]
  exact M30_bounds_small (m % 30) (Nat.mod_lt m (by decide))

private lemma M30_small_ones :
    M30 1 = 1 ∧ M30 2 = 1 ∧ M30 3 = 1 ∧ M30 4 = 1 ∧ M30 5 = 1 ∧ M30 6 = 0 := by decide

private lemma logFact_floor_div_eq_sum {x : ℝ} (hx : 0 ≤ x) (d : ℕ) (hd : 0 < d) :
    logFact ⌊x / (d : ℝ)⌋₊ =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, if d ∣ m then psi (x / (m : ℝ)) else 0 := by
  rw [floor_div_nat hx d, logFact_eq_sum_psi]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
    refine ⟨⟨Nat.mul_pos hd hj.1, ?_⟩, dvd_mul_right d j⟩
    have := (Nat.le_div_iff_mul_le hd).mp hj.2
    linarith
  · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm.2 with ⟨j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_Icc]
    refine ⟨Nat.pos_of_mul_pos_left (by omega : 0 < d * j), ?_⟩
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    exact hm.1.2
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    unfold psi
    congr 1
    rw [floor_nat_div, floor_div_nat hx (d * j), Nat.div_div_eq_div_mul]

/-- Exact expansion `S(x) = ∑_{m=1}^{⌊x⌋} μ_30(m) ψ(x/m)`. -/
lemma chebS_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    chebS x = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (mu30 m : ℝ) * psi (x / (m : ℝ)) := by
  unfold chebS
  have h1 : logFact ⌊x⌋₊ = ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, psi (x / (m : ℝ)) := by
    have := logFact_floor_div_eq_sum hx 1 (by decide)
    simpa using this
  have h2 := logFact_floor_div_eq_sum hx 2 (by decide)
  have h3 := logFact_floor_div_eq_sum hx 3 (by decide)
  have h5 := logFact_floor_div_eq_sum hx 5 (by decide)
  have h30 := logFact_floor_div_eq_sum hx 30 (by decide)
  norm_num at h2 h3 h5 h30
  rw [h1, h2, h3, h5, h30]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  unfold mu30
  split_ifs <;> push_cast <;> ring

/-- Discrete Abel summation on `1..N`. -/
private lemma abel_sum (w : ℕ → ℝ) (f : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, w m * f m) =
      (∑ j ∈ Finset.Icc 1 N, w j) * f N +
      ∑ m ∈ Finset.Icc 1 (N - 1), (∑ j ∈ Finset.Icc 1 m, w j) * (f m - f (m + 1)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hW : ∑ j ∈ Finset.Icc 1 (k + 1), w j = (∑ j ∈ Finset.Icc 1 k, w j) + w (k + 1) := by
        rw [hIcc1, Finset.sum_insert (by simp), add_comm]
      have hL : ∑ m ∈ Finset.Icc 1 (k + 1), w m * f m =
          w (k + 1) * f (k + 1) + ∑ m ∈ Finset.Icc 1 k, w m * f m := by
        rw [hIcc1, Finset.sum_insert (by simp)]
      rw [hL, ih hk1, hW]
      simp only [Nat.add_sub_cancel]
      have hR : ∑ m ∈ Finset.Icc 1 k, (∑ j ∈ Finset.Icc 1 m, w j) * (f m - f (m + 1)) =
          (∑ j ∈ Finset.Icc 1 k, w j) * (f k - f (k + 1)) +
          ∑ m ∈ Finset.Icc 1 (k - 1), (∑ j ∈ Finset.Icc 1 m, w j) * (f m - f (m + 1)) := by
        conv_lhs => rw [hIcc2]
        rw [Finset.sum_insert (by simp; omega)]
      rw [hR]
      ring

private lemma tele_diff (f : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 (N - 1), (f m - f (m + 1)) = f 1 - f N := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      simp only [Nat.add_sub_cancel]
      rw [hIcc, Finset.sum_insert (by simp; omega), ih hk1]
      ring

/-- Exact Abel bound (upper): `S(x) ≤ ψ(x)` for all `x ≥ 0`. -/
theorem chebS_le_psi {x : ℝ} (hx : 0 ≤ x) : chebS x ≤ psi x := by
  rw [chebS_eq_sum_psi hx]
  by_cases hx1 : x < 1
  · have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    simp [h0, psi_nonneg]
  · push Not at hx1
    set N := ⌊x⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx1)
    have habel := abel_sum (fun m => (mu30 m : ℝ)) (fun m => psi (x / (m : ℝ))) N hN1
    rw [habel]
    have hW_eq : ∀ m, ∑ j ∈ Finset.Icc 1 m, (mu30 j : ℝ) = (M30 m : ℝ) := by
      intro m; unfold M30; push_cast; rfl
    simp only [hW_eq]
    have hM_le : ∀ m, (M30 m : ℝ) ≤ 1 := fun m => by exact_mod_cast (M30_bounds m).2
    have hf_nonneg : ∀ m, 0 ≤ psi (x / (m : ℝ)) := fun m => psi_nonneg _
    have hf_diff : ∀ m : ℕ, 1 ≤ m → 0 ≤ psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx hm_pos (by exact_mod_cast Nat.le_succ m)
      linarith [psi_mono hle]
    have hterm1 : (M30 N : ℝ) * psi (x / (N : ℝ)) ≤ 1 * psi (x / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (hM_le N) (hf_nonneg N)
    have hterm2 : ∑ m ∈ Finset.Icc 1 (N - 1), (M30 m : ℝ) *
        (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) ≤
        ∑ m ∈ Finset.Icc 1 (N - 1), 1 * (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) := by
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul_of_nonneg_right (hM_le m) (hf_diff m (Finset.mem_Icc.mp hm).1)
    have htele : 1 * psi (x / (N : ℝ)) +
        ∑ m ∈ Finset.Icc 1 (N - 1), 1 * (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) =
        psi x := by
      have hsum := tele_diff (fun m => psi (x / (m : ℝ))) N hN1
      simp only [one_mul, hsum, Nat.cast_one, div_one]
      ring
    linarith

/-- Exact Abel bound (lower): `ψ(x) - ψ(x / 6) ≤ S(x)` for all `x ≥ 0`. -/
theorem psi_sub_div_six_le_chebS {x : ℝ} (hx : 0 ≤ x) : psi x - psi (x / 6) ≤ chebS x := by
  rw [chebS_eq_sum_psi hx]
  by_cases hx1 : x < 1
  · have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    have h0' : psi x = 0 := psi_zero_of_lt_one hx1
    have h0'' : psi (x / 6) = 0 := psi_zero_of_lt_one (by linarith)
    simp [h0, h0', h0'']
  · push Not at hx1
    set N := ⌊x⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx1)
    have habel := abel_sum (fun m => (mu30 m : ℝ)) (fun m => psi (x / (m : ℝ))) N hN1
    rw [habel]
    have hW_eq : ∀ m, ∑ j ∈ Finset.Icc 1 m, (mu30 j : ℝ) = (M30 m : ℝ) := by
      intro m; unfold M30; push_cast; rfl
    simp only [hW_eq]
    have hM_nonneg : ∀ m, (0 : ℝ) ≤ (M30 m : ℝ) := fun m => by exact_mod_cast (M30_bounds m).1
    have hf_diff : ∀ m : ℕ, 1 ≤ m → 0 ≤ psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hle : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx hm_pos (by exact_mod_cast Nat.le_succ m)
      linarith [psi_mono hle]
    by_cases hN6 : N < 6
    · -- Every m ∈ [1, N] has M30 m = 1, and x / 6 < 1 so psi(x / 6) = 0!
      have hx6 : x / 6 < 1 := by
        have : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
        have hN5 : (N : ℝ) ≤ 5 := by exact_mod_cast (show N ≤ 5 by omega)
        linarith
      rw [psi_zero_of_lt_one hx6, sub_zero]
      have hM1 : ∀ m ∈ Finset.Icc 1 N, (M30 m : ℝ) = 1 := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
          simp [M30_small_ones.1, M30_small_ones.2.1, M30_small_ones.2.2.1,
            M30_small_ones.2.2.2.1, M30_small_ones.2.2.2.2.1]
      rw [hM1 N (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩), one_mul]
      have hsum_eq : ∑ m ∈ Finset.Icc 1 (N - 1), (M30 m : ℝ) *
          (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Icc 1 (N - 1), (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        rw [hM1 m (Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩), one_mul]
      rw [hsum_eq]
      have htele := tele_diff (fun m => psi (x / (m : ℝ))) N hN1
      rw [htele, Nat.cast_one, div_one]; linarith
    · -- N ≥ 6: keep only m ∈ {1, 2, 3, 4, 5} (where M30 m = 1) and drop nonneg terms
      have hsub : Finset.Icc 1 5 ⊆ Finset.Icc 1 (N - 1) := by
        intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      have hdrop : ∑ m ∈ Finset.Icc 1 5, (M30 m : ℝ) *
          (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) ≤
          ∑ m ∈ Finset.Icc 1 (N - 1), (M30 m : ℝ) *
          (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m hm _
        exact mul_nonneg (hM_nonneg m) (hf_diff m (Finset.mem_Icc.mp hm).1)
      have hhead : ∑ m ∈ Finset.Icc 1 5, (M30 m : ℝ) *
          (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) = psi x - psi (x / 6) := by
        have hM1 : ∀ m ∈ Finset.Icc 1 5, (M30 m : ℝ) = 1 := by
          intro m hm
          have hm' := Finset.mem_Icc.mp hm
          have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
            simp [M30_small_ones.1, M30_small_ones.2.1, M30_small_ones.2.2.1,
              M30_small_ones.2.2.2.1, M30_small_ones.2.2.2.2.1]
        have hsum_eq : ∑ m ∈ Finset.Icc (1 : ℕ) 5, (M30 m : ℝ) *
            (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) =
            ∑ m ∈ Finset.Icc (1 : ℕ) (6 - 1), (psi (x / (m : ℝ)) - psi (x / ((m + 1 : ℕ) : ℝ))) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [hM1 m hm, one_mul]
        rw [hsum_eq, tele_diff (fun m => psi (x / (m : ℝ))) 6 (by decide)]
        norm_num
      have htail_nonneg : 0 ≤ (M30 N : ℝ) * psi (x / (N : ℝ)) :=
        mul_nonneg (hM_nonneg N) (psi_nonneg _)
      linarith

/-! ## Section 4: Explicit `ψ(x)` lower and upper bounds -/

private lemma log_30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma log_6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  have h : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]

private lemma AC_bounds :
    (0.921292 : ℝ) < Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 ∧
    Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30 < (0.921293 : ℝ) := by
  rw [log_30_eq]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a := Real.log_three_gt_d9
  have h3b := Real.log_three_lt_d9
  have h5a := Real.log_five_gt_d9
  have h5b := Real.log_five_lt_d9
  constructor <;> linarith

lemma chebS_bounds {x : ℝ} (hx : 30 ≤ x) :
    (0.921292 : ℝ) * x - 5 * Real.log x + 5.8 ≤ chebS x ∧
    chebS x ≤ (0.921293 : ℝ) * x + 5 * Real.log x - 7.8 := by
  have hx_pos : 0 < x := by linarith
  have h1 := logFact_bounds_real (t := x) (by linarith)
  have h2 := logFact_bounds_real (t := x / 2) (by linarith)
  have h3 := logFact_bounds_real (t := x / 3) (by linarith)
  have h5 := logFact_bounds_real (t := x / 5) (by linarith)
  have h30 := logFact_bounds_real (t := x / 30) (by linarith)
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx_pos.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx_pos.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx_pos.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hx_pos.ne' (by norm_num)
  have hmain :
      (x * Real.log x - x + 1) - (x / 2 * Real.log (x / 2) - x / 2 + 1) -
      (x / 3 * Real.log (x / 3) - x / 3 + 1) - (x / 5 * Real.log (x / 5) - x / 5 + 1) +
      (x / 30 * Real.log (x / 30) - x / 30 + 1) =
      (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * x - 1 := by
    rw [hl2, hl3, hl5, hl30]; ring
  have herr :
      Real.log x + Real.log (x / 2) + Real.log (x / 3) + Real.log (x / 5) + Real.log (x / 30) =
      5 * Real.log x - 2 * Real.log 30 := by
    rw [hl2, hl3, hl5, hl30, log_30_eq]; ring
  have h30_gt : (3.401 : ℝ) < Real.log 30 := by
    rw [log_30_eq]
    have := Real.log_two_gt_d9; have := Real.log_three_gt_d9; have := Real.log_five_gt_d9
    linarith
  obtain ⟨hAC_lo, hAC_hi⟩ := AC_bounds
  unfold chebS
  constructor
  · have hstep : (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * x - 1 -
        (5 * Real.log x - 2 * Real.log 30) ≤
        logFact ⌊x⌋₊ - logFact ⌊x / 2⌋₊ - logFact ⌊x / 3⌋₊ - logFact ⌊x / 5⌋₊ + logFact ⌊x / 30⌋₊ := by
      linarith [h1.1, h2.2, h3.2, h5.2, h30.1, hmain, herr]
    have hmul : (0.921292 : ℝ) * x ≤
        (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * x :=
      mul_le_mul_of_nonneg_right (le_of_lt hAC_lo) (le_of_lt hx_pos)
    linarith
  · have hstep : logFact ⌊x⌋₊ - logFact ⌊x / 2⌋₊ - logFact ⌊x / 3⌋₊ - logFact ⌊x / 5⌋₊ + logFact ⌊x / 30⌋₊ ≤
        (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * x - 1 +
        (5 * Real.log x - 2 * Real.log 30) := by
      linarith [h1.2, h2.1, h3.1, h5.1, h30.2, hmain, herr]
    have hmul : (Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30) * x ≤
        (0.921293 : ℝ) * x :=
      mul_le_mul_of_nonneg_right (le_of_lt hAC_hi) (le_of_lt hx_pos)
    linarith

/-- Explicit lower bound on `ψ(x)` for all `x ≥ 30`. -/
theorem psi_lower {x : ℝ} (hx : 30 ≤ x) :
    (0.921292 : ℝ) * x - 5 * Real.log x + 5.8 ≤ psi x :=
  le_trans (chebS_bounds hx).1 (chebS_le_psi (by linarith))

private lemma minFac_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) : (p ^ m).minFac = p := by
  have hne1 : p ^ m ≠ 1 := by
    have h2 : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
    omega
  have hq_pr : (p ^ m).minFac.Prime := Nat.minFac_prime hne1
  have hq_dvd : (p ^ m).minFac ∣ p ^ m := Nat.minFac_dvd (p ^ m)
  exact (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp (hq_pr.dvd_of_dvd_pow hq_dvd)

private def ppBase29 (k : ℕ) : ℕ :=
  if k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 then 2
  else if k = 3 ∨ k = 9 ∨ k = 27 then 3
  else if k = 5 ∨ k = 25 then 5
  else if k = 7 ∨ k = 11 ∨ k = 13 ∨ k = 17 ∨ k = 19 ∨ k = 23 ∨ k = 29 then k
  else 1

private lemma vonMangoldt_le_log_ppBase29 {k : ℕ} (hk : k ∈ Finset.Icc 1 29) :
    Λ k ≤ Real.log (ppBase29 k : ℝ) := by
  rw [vonMangoldt_apply]
  split_ifs with hpp
  · rcases (isPrimePow_nat_iff k).mp hpp with ⟨p, m, hp, hm, rfl⟩
    have hmf : (p ^ m).minFac = p := minFac_prime_pow hp hm
    rw [hmf]
    have hle29 : p ^ m ≤ 29 := (Finset.mem_Icc.mp hk).2
    have hp_le : p ≤ 29 := le_trans (Nat.le_self_pow hm.ne' p) hle29
    have hm_le : m ≤ 4 := by
      by_contra h5
      have h32 : 2 ^ 5 ≤ p ^ m := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_left hp.two_le m)
      omega
    have hmatch : ppBase29 (p ^ m) = p := by
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
          p = 19 ∨ p = 23 ∨ p = 29 := by
        have hmem : p ∈ (List.range 30).filter Nat.Prime := by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨by omega, hp⟩
        have hlist : (List.range 30).filter Nat.Prime = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] := by
          decide
        rw [hlist] at hmem
        simpa using hmem
      have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hm_cases with rfl | rfl | rfl | rfl <;> norm_num at hle29 <;> decide
    rw [hmatch]
  · exact Real.log_nonneg (by
      have : 1 ≤ ppBase29 k := by unfold ppBase29; split_ifs <;> omega
      exact_mod_cast this)

/-- Base-case bound `ψ(x) ≤ 29` for all `x < 30`. -/
private lemma psi_le_29_of_lt_30 {x : ℝ} (hx : x < 30) : psi x ≤ 29 := by
  have hle : psi x ≤ psi 29 := by
    unfold psi
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      have hfl : ⌊x⌋₊ ≤ 29 := by
        by_cases hx0 : 0 ≤ x
        · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hx0).mpr hx)
        · rw [Nat.floor_of_nonpos (by linarith)]; omega
      rw [Nat.floor_ofNat]
      exact ⟨hk.1, le_trans hk.2 hfl⟩
    · intro _ _ _; exact vonMangoldt_nonneg
  have hsum_le : psi 29 ≤ ∑ k ∈ Finset.Icc 1 29, Real.log (ppBase29 k : ℝ) := by
    unfold psi
    rw [Nat.floor_ofNat]
    exact Finset.sum_le_sum (fun k hk => vonMangoldt_le_log_ppBase29 hk)
  have hlog_prod : ∑ k ∈ Finset.Icc 1 29, Real.log (ppBase29 k : ℝ) =
      Real.log (∏ k ∈ Finset.Icc 1 29, (ppBase29 k : ℝ)) := by
    rw [Real.log_prod]
    intro k _
    have : 1 ≤ ppBase29 k := by unfold ppBase29; split_ifs <;> omega
    positivity
  have hprod_val : (∏ k ∈ Finset.Icc 1 29, ppBase29 k) = 2329089562800 := by decide
  have hprod_r : (∏ k ∈ Finset.Icc 1 29, (ppBase29 k : ℝ)) = (2329089562800 : ℝ) := by
    rw [← Nat.cast_prod, hprod_val]; norm_num
  have he29 : (2329089562800 : ℝ) < Real.exp 29 := by
    have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.71 : ℝ) ^ 29 < (Real.exp 1) ^ 29 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, mul_one] at hpow
    have hnum : (2329089562800 : ℝ) < (2.71 : ℝ) ^ 29 := by norm_num
    exact lt_trans hnum hpow
  have h29 : psi 29 ≤ 29 := by
    rw [hprod_r] at hlog_prod
    calc psi 29 ≤ Real.log (2329089562800 : ℝ) := by linarith
      _ ≤ 29 := (Real.log_le_iff_le_exp (by norm_num)).mpr (le_of_lt he29)
  linarith

/-- Telescoping sum over `j = 0..K-1` of `S(x / 6^j)` gives `ψ(x) - ψ(x / 6^K) ≤ ∑ S(x / 6^j)`. -/
private lemma psi_sub_div_six_pow_le {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    psi x - psi (x / 6 ^ K) ≤ ∑ j ∈ Finset.range K, chebS (x / 6 ^ j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep := psi_sub_div_six_le_chebS (x := x / 6 ^ K) (by positivity)
    rw [div_div, ← pow_succ] at hstep
    linarith

/-- Explicit upper bound on `ψ(x)` for all `x ≥ 1` (zero integrals!). -/
theorem psi_upper {x : ℝ} (hx : 1 ≤ x) :
    psi x ≤ (1.10556 : ℝ) * x + (1.40 : ℝ) * (Real.log x) ^ 2 + 30 := by
  by_cases hx30 : x < 30
  · have h29 := psi_le_29_of_lt_30 hx30
    have hsq : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hx30
    -- Choose least K ≥ 1 such that x / 6^K < 30 (so x / 6^j ≥ 30 for all j < K)
    have hexK : ∃ K : ℕ, x < 30 * (6 : ℝ) ^ K := by
      refine ⟨⌊x⌋₊ + 1, ?_⟩
      have h1 : x < (⌊x⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ + 1 : ℝ) ≤ (6 : ℝ) ^ (⌊x⌋₊ + 1) := by
        exact_mod_cast le_of_lt (Nat.lt_pow_self (a := 6) (by decide) (n := ⌊x⌋₊ + 1))
      linarith
    classical
    let K := Nat.find hexK
    have hK_lt : x < 30 * (6 : ℝ) ^ K := Nat.find_spec hexK
    have hK_pos : 1 ≤ K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, pow_zero, mul_one] at hK_lt
      linarith
    have hK_ge : ∀ j < K, 30 ≤ x / (6 : ℝ) ^ j := by
      intro j hj
      have hnot : ¬ x < 30 * (6 : ℝ) ^ j := Nat.find_min hexK hj
      push Not at hnot
      rw [le_div_iff₀ (by positivity)]
      exact hnot
    have htele := psi_sub_div_six_pow_le (by linarith : 0 ≤ x) K
    have htail : psi (x / (6 : ℝ) ^ K) ≤ 29 := by
      apply psi_le_29_of_lt_30
      rw [div_lt_iff₀ (by positivity)]
      exact hK_lt
    -- Bound each term chebS (x / 6^j) for j < K
    have hsum_le : ∑ j ∈ Finset.range K, chebS (x / 6 ^ j) ≤
        ∑ j ∈ Finset.range K, ((0.921293 : ℝ) * (x / 6 ^ j) + 5 * Real.log (x / 6 ^ j) - 7.8) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (chebS_bounds (hK_ge j (Finset.mem_range.mp hj))).2
    -- Split geometric sum and log sum
    have hgeom : ∑ j ∈ Finset.range K, (0.921293 : ℝ) * (x / 6 ^ j) ≤ (1.10556 : ℝ) * x := by
      have hpull : ∑ j ∈ Finset.range K, (0.921293 : ℝ) * (x / 6 ^ j) =
          (0.921293 : ℝ) * x * ∑ j ∈ Finset.range K, ((1 / 6 : ℝ) ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [one_div, inv_pow, div_eq_mul_inv]; ring
      rw [hpull, geom_sum_eq (by norm_num : (1 / 6 : ℝ) ≠ 1)]
      have hpow_nonneg : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ K := by positivity
      have hfrac : ((1 / 6 : ℝ) ^ K - 1) / (1 / 6 - 1) ≤ 6 / 5 := by
        have hrew : ((1 / 6 : ℝ) ^ K - 1) / (1 / 6 - 1) = 6 / 5 - 6 / 5 * (1 / 6 : ℝ) ^ K := by ring
        linarith
      nlinarith
    have hlog_sum : ∑ j ∈ Finset.range K, (5 * Real.log (x / 6 ^ j) - 7.8) ≤
        (1.40 : ℝ) * (Real.log x) ^ 2 + 1 := by
      have hx_pos : 0 < x := by linarith
      have hrew : ∑ j ∈ Finset.range K, (5 * Real.log (x / 6 ^ j) - 7.8) =
          (K : ℝ) * (5 * Real.log x - 7.8) -
          5 * Real.log 6 * ((K : ℝ) * ((K : ℝ) - 1) / 2) := by
        have hstep : ∀ j ∈ Finset.range K,
            5 * Real.log (x / (6 : ℝ) ^ j) - 7.8 =
            (5 * Real.log x - 7.8) - 5 * Real.log 6 * (j : ℝ) := by
          intro j _
          rw [Real.log_div hx_pos.ne' (by positivity), Real.log_pow]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        have hsum_j : ∑ j ∈ Finset.range K, (j : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
          clear * -
          induction K with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        rw [hsum_j]
      rw [hrew]
      have hl6_gt : (1.79175 : ℝ) < Real.log 6 := by
        rw [log_6_eq]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hl6_lt : Real.log 6 < (1.79177 : ℝ) := by
        rw [log_6_eq]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
      have hKK1 : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
        nlinarith
      -- Complete the square using c = 5 * 1.79175 / 2 = 4.479375:
      -- K*(5*L - 7.8) - 4.479375 * K * (K - 1) = -4.479375 * K^2 + (5*L - 3.320625) * K
      -- ≤ (5*L - 3.320625)^2 / (4 * 4.479375) ≤ 1.40 * L^2 + 1!
      have hquad : (K : ℝ) * (5 * Real.log x - 7.8) -
          5 * (1.79175 : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) / 2) ≤
          (1.40 : ℝ) * (Real.log x) ^ 2 + 1 := by
        have hsq : 0 ≤ (4.479375 * (K : ℝ) - (5 * Real.log x - 3.320625) / 2) ^ 2 :=
          sq_nonneg _
        have hLx : 3.4 ≤ Real.log x := by
          have : Real.log 30 ≤ Real.log x := Real.log_le_log (by norm_num) hx30
          rw [log_30_eq] at this
          linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
        nlinarith
      nlinarith
    have hsplit : ∑ j ∈ Finset.range K,
        ((0.921293 : ℝ) * (x / 6 ^ j) + 5 * Real.log (x / 6 ^ j) - 7.8) =
        (∑ j ∈ Finset.range K, (0.921293 : ℝ) * (x / 6 ^ j)) +
        (∑ j ∈ Finset.range K, (5 * Real.log (x / 6 ^ j) - 7.8)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith

/-! ## Section 5: `θ(x)` lower bound from `ψ(x)` and `π(x) ≥ θ(x) / log x` -/

/-- Prime-power gap `ψ(x) - θ(x) ≤ ψ(x^{1/2}) + ψ(x^{1/3}) + (log x / log 2) * ψ(x^{1/4})`. -/
theorem theta_lower_of_psi {x : ℝ} (hx : 2 ≤ x) :
    psi x - psi (x ^ ((1 : ℝ) / 2)) - psi (x ^ ((1 : ℝ) / 3)) -
      (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) ≤ theta x := by
  have hx_pos : 0 < x := by linarith
  -- Partition prime powers n ≤ ⌊x⌋₊ by exponent k = 1 (in theta), k = 2, k = 3, k ≥ 4
  -- Every prime power n = p^k with p prime, k ≥ 2 satisfies p ≤ x^(1/k) and 2^k ≤ n ≤ x.
  set N := ⌊x⌋₊
  set Kmax := Nat.log 2 N
  -- Show ψ(x) - θ(x) ≤ ∑_{k=2}^{Kmax} θ(x^(1/k))
  have hgap : psi x - theta x ≤ ∑ k ∈ Finset.Icc 2 Kmax, theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
    -- Express psi x - theta x as sum over non-prime prime powers n ∈ Icc 1 N
    have hsub_pr : (Finset.range (N + 1)).filter Nat.Prime ⊆ Finset.Icc 1 N := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]; exact ⟨hp.2.one_le, by omega⟩
    have hdiff : psi x - theta x =
        ∑ n ∈ (Finset.Icc 1 N) \ ((Finset.range (N + 1)).filter Nat.Prime), Λ n := by
      unfold psi theta
      have hth : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) =
          ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Λ p :=
        Finset.sum_congr rfl (fun p hp => (vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm)
      rw [hth]
      have hs := Finset.sum_sdiff (f := fun n => Λ n) hsub_pr
      linarith
    rw [hdiff]
    -- Map each non-prime prime power n = p^k (k ≥ 2) injectively into ∑_{k=2}^{Kmax} ∑_{p ≤ x^(1/k)} log p
    have hsum_sigma : ∑ k ∈ Finset.Icc 2 Kmax, theta (x ^ ((1 : ℝ) / (k : ℝ))) =
        ∑ kp ∈ (Finset.Icc 2 Kmax).sigma (fun k =>
          (Finset.range (⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊ + 1)).filter Nat.Prime), Real.log (kp.2 : ℝ) := by
      unfold theta; rw [Finset.sum_sigma']
    rw [hsum_sigma]
    -- Filter source to IsPrimePow only (others have Λ n = 0)
    have hfilt : ∑ n ∈ (Finset.Icc 1 N) \ ((Finset.range (N + 1)).filter Nat.Prime), Λ n =
        ∑ n ∈ ((Finset.Icc 1 N) \ ((Finset.range (N + 1)).filter Nat.Prime)).filter IsPrimePow,
          Real.log (n.minFac : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _; rw [vonMangoldt_apply]
    rw [hfilt]
    -- Map n ↦ ⟨n.primeFactorsList.length, n.minFac⟩
    set S := ((Finset.Icc 1 N) \ ((Finset.range (N + 1)).filter Nat.Prime)).filter IsPrimePow
    let phi : ℕ → Σ _ : ℕ, ℕ := fun n => ⟨n.primeFactorsList.length, n.minFac⟩
    have hinj : Set.InjOn phi S := by
      intro n₁ hn₁ n₂ hn₂ heq
      simp only [phi, Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hlen, hmin⟩
      have hpp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
      have hpp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
      rcases (isPrimePow_nat_iff n₁).mp hpp1 with ⟨p₁, k₁, hp1, hk1, hpk1⟩
      rcases (isPrimePow_nat_iff n₂).mp hpp2 with ⟨p₂, k₂, hp2, hk2, hpk2⟩
      have hm1 : n₁.minFac = p₁ := hpk1 ▸ minFac_prime_pow hp1 hk1
      have hm2 : n₂.minFac = p₂ := hpk2 ▸ minFac_prime_pow hp2 hk2
      have hl1 : n₁.primeFactorsList.length = k₁ := hpk1 ▸ omega_pow hp1 k₁
      have hl2 : n₂.primeFactorsList.length = k₂ := hpk2 ▸ omega_pow hp2 k₂
      rw [← hpk1, ← hpk2, ← hm1, ← hm2, ← hl1, ← hl2, hmin, hlen]
    have himg_eq : ∑ n ∈ S, Real.log (n.minFac : ℝ) =
        ∑ kp ∈ S.image phi, Real.log (kp.2 : ℝ) := by
      rw [Finset.sum_image hinj]
    rw [himg_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro kp hkp
      rcases Finset.mem_image.mp hkp with ⟨n, hn, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_range, not_and] at hn
      rcases hn with ⟨⟨⟨hn1, hnN⟩, hnotp⟩, hpp⟩
      rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp_pr, hk_pos, hpk⟩
      have hnp : ¬ n.Prime := fun h => hnotp (by omega) h
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hpk
        exact hnp (hpk ▸ hp_pr)
      have hmin : n.minFac = p := by
        rw [← hpk]; exact minFac_prime_pow hp_pr hk_pos
      have hlen : n.primeFactorsList.length = k := by
        rw [← hpk, omega_pow hp_pr k]
      simp only [phi, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_range, hmin, hlen]
      have h2k_le : 2 ^ k ≤ N := by
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
          _ = n := hpk
          _ ≤ N := hnN
      have hk_le_K : k ≤ Kmax := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2k_le
      have hp_le_root : p ≤ ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊ := by
        apply Nat.le_floor
        have hpk_r : (p : ℝ) ^ k ≤ x := by
          have : (p ^ k : ℕ) ≤ N := hpk.symm ▸ hnN
          have h1 : ((p ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          have h2 : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
          push_cast at h1; linarith
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
        have hpow := Real.rpow_le_rpow (by positivity) hpk_r (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hk_pos_r.ne', Real.rpow_one] at hpow
        exact hpow
      exact ⟨⟨hk2, hk_le_K⟩, by omega, hp_pr⟩
    · intro kp hkp _
      simp only [Finset.mem_sigma, Finset.mem_filter] at hkp
      exact Real.log_nonneg (by exact_mod_cast hkp.2.2.one_le)
  -- Bound ∑_{k=2}^{Kmax} θ(x^(1/k)) ≤ ψ(x^(1/2)) + ψ(x^(1/3)) + (log x / log 2) * ψ(x^(1/4))
  have hsum_bd : ∑ k ∈ Finset.Icc 2 Kmax, theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤
      psi (x ^ ((1 : ℝ) / 2)) + psi (x ^ ((1 : ℝ) / 3)) +
      (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) := by
    have hK_le_log : (Kmax : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      have h2K : (2 : ℝ) ^ Kmax ≤ x := by
        have h1 : 2 ^ Kmax ≤ N := Nat.pow_log_le_self 2 (by
          have : 2 ≤ N := Nat.le_floor hx; omega)
        have h1r : ((2 ^ Kmax : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        have h2r : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
        push_cast at h1r; linarith
      have hlog := Real.log_le_log (by positivity) h2K
      rwa [Real.log_pow] at hlog
    by_cases hK2 : Kmax < 2
    · have hempty : Finset.Icc 2 Kmax = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      have h0 := psi_nonneg (x ^ ((1 : ℝ) / 2))
      have h1 := psi_nonneg (x ^ ((1 : ℝ) / 3))
      have h2 : 0 ≤ (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) :=
        mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos (by norm_num))))
          (psi_nonneg _)
      linarith
    · by_cases hK3 : Kmax = 2
      · rw [hK3]
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
        have h2 := theta_le_psi (x ^ ((1 : ℝ) / 2))
        have h3 := psi_nonneg (x ^ ((1 : ℝ) / 3))
        have h4 : 0 ≤ (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) :=
          mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos (by norm_num))))
            (psi_nonneg _)
        linarith
      · have hK3_ge : 3 ≤ Kmax := by omega
        have hsplit : Finset.Icc 2 Kmax = insert 2 (insert 3 (Finset.Icc 4 Kmax)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h2 : theta (x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ≤ psi (x ^ ((1 : ℝ) / 2)) := by
          simpa using theta_le_psi (x ^ ((1 : ℝ) / 2))
        have h3 : theta (x ^ ((1 : ℝ) / ((3 : ℕ) : ℝ))) ≤ psi (x ^ ((1 : ℝ) / 3)) := by
          simpa using theta_le_psi (x ^ ((1 : ℝ) / 3))
        have htail : ∑ k ∈ Finset.Icc 4 Kmax, theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤
            (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) := by
          have hle_each : ∀ k ∈ Finset.Icc 4 Kmax,
              theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤ psi (x ^ ((1 : ℝ) / 4)) := by
            intro k hk
            have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
            have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 4 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk4)
            have hrpow : x ^ ((1 : ℝ) / (k : ℝ)) ≤ x ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
            exact le_trans (theta_le_psi _) (psi_mono hrpow)
          calc ∑ k ∈ Finset.Icc 4 Kmax, theta (x ^ ((1 : ℝ) / (k : ℝ)))
              ≤ ∑ _k ∈ Finset.Icc 4 Kmax, psi (x ^ ((1 : ℝ) / 4)) := Finset.sum_le_sum hle_each
            _ = ((Finset.Icc 4 Kmax).card : ℝ) * psi (x ^ ((1 : ℝ) / 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Kmax : ℝ) * psi (x ^ ((1 : ℝ) / 4)) := by
              apply mul_le_mul_of_nonneg_right _ (psi_nonneg _)
              have hcard : (Finset.Icc 4 Kmax).card ≤ Kmax := by rw [Nat.card_Icc]; omega
              exact_mod_cast hcard
            _ ≤ (Real.log x / Real.log 2) * psi (x ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_right hK_le_log (psi_nonneg _)
        linarith
  linarith

/-- Lower bound `θ(x) / log x ≤ π(⌊x⌋₊)` for all `x > 1`. -/
theorem theta_div_log_le_pi {x : ℝ} (hx : 1 < x) :
    theta x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  rw [div_le_iff₀ hlog_pos]
  unfold theta
  rw [primeCounting_eq_card_filter]
  calc ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log x := by
        apply Finset.sum_le_sum
        intro p hp
        have hpm := Finset.mem_filter.mp hp
        have hp_le : (p : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hpm.1))
          (Nat.floor_le (by linarith))
        exact Real.log_le_log (by exact_mod_cast hpm.2.pos) hp_le
    _ = (((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime).card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Section 6: Finite-cut telescoping upper bound on `π(⌊x⌋₊)` (0 integrals!) -/

/-- Single interval step: for `1 < u ≤ v`, `π(⌊v⌋₊) - π(⌊u⌋₊) ≤ (θ(v) - θ(u)) / log u`. -/
lemma pi_sub_le_theta_sub_div_log {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    (Nat.primeCounting ⌊v⌋₊ : ℝ) - (Nat.primeCounting ⌊u⌋₊ : ℝ) ≤
      (theta v - theta u) / Real.log u := by
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  rw [le_div_iff₀ hlog_pos]
  have hsub : (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime ⊆
      (Finset.range (⌊v⌋₊ + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    have hfl : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
    exact ⟨by omega, hp.2⟩
  have hpi_diff : (Nat.primeCounting ⌊v⌋₊ : ℝ) - (Nat.primeCounting ⌊u⌋₊ : ℝ) =
      (((Finset.range (⌊v⌋₊ + 1)).filter Nat.Prime \
        (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime).card : ℝ) := by
    rw [primeCounting_eq_card_filter, primeCounting_eq_card_filter, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  have hth_diff : theta v - theta u =
      ∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter Nat.Prime \
        (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold theta
    have := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
    linarith
  rw [hpi_diff, hth_diff]
  calc (((Finset.range (⌊v⌋₊ + 1)).filter Nat.Prime \
          (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime).card : ℝ) * Real.log u
      = ∑ _p ∈ (Finset.range (⌊v⌋₊ + 1)).filter Nat.Prime \
          (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime, Real.log u := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter Nat.Prime \
          (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hp
        have hgt : ⌊u⌋₊ < p := by
          by_contra hle; exact hp.2 (by omega) hp.1.2
        have hu_lt_p : u < (p : ℝ) := (Nat.floor_lt (by linarith)).mp hgt
        exact Real.log_le_log (by linarith) (le_of_lt hu_lt_p)

lemma primeCounting_floor_le_self {y : ℝ} (hy : 0 ≤ y) :
    (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ y := by
  have hnat : Nat.primeCounting ⌊y⌋₊ ≤ ⌊y⌋₊ := by
    rw [primeCounting_eq_card_filter]
    have h0 : ¬ Nat.Prime 0 := by decide
    have hsub : (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]; exact ⟨hp.2.one_le, by omega⟩
    calc ((Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime).card
        ≤ (Finset.Icc 1 ⌊y⌋₊).card := Finset.card_le_card hsub
      _ = ⌊y⌋₊ := by simp
  exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hy)

/-- Telescoping sum over finite cuts for upper-bounding `π(⌊last⌋₊)`. -/
noncomputable def piUpperChain (prev : ℝ) : List ℝ → ℝ
  | [] => 0
  | [last] => psi last / Real.log prev
  | mid :: rest =>
      psi mid * (1 / Real.log prev - 1 / Real.log mid) + piUpperChain mid rest

/-- Sharper invariant keeping `theta u / Real.log u` on the LHS so intermediate
`theta mid / Real.log mid` terms cancel cleanly between adjacent intervals. -/
private lemma pi_upper_step_chain_aux {u : ℝ} (hu : 1 < u) :
    ∀ (cuts : List ℝ), cuts ≠ [] →
      (u :: cuts).Pairwise (· ≤ ·) →
      (Nat.primeCounting ⌊(u :: cuts).getLast (List.cons_ne_nil u cuts)⌋₊ : ℝ) -
        (Nat.primeCounting ⌊u⌋₊ : ℝ) + theta u / Real.log u ≤
        piUpperChain u cuts := by
  intro cuts
  induction cuts generalizing u with
  | nil => intro hne; exact absurd rfl hne
  | cons mid rest ih =>
    intro _ hsort
    rw [List.pairwise_cons] at hsort
    have hum : u ≤ mid := hsort.1 mid (by simp)
    have hstep := pi_sub_le_theta_sub_div_log hu hum
    have hlu_pos : 0 < Real.log u := Real.log_pos hu
    cases rest with
    | nil =>
      simp only [List.getLast_cons_cons, List.getLast_singleton, piUpperChain]
      have hth_m : theta mid / Real.log u ≤ psi mid / Real.log u :=
        div_le_div_of_nonneg_right (theta_le_psi mid) (le_of_lt hlu_pos)
      have hsub_eq : (theta mid - theta u) / Real.log u =
          theta mid / Real.log u - theta u / Real.log u := sub_div _ _ _
      linarith
    | cons nxt rest' =>
      have hmid_gt1 : 1 < mid := lt_of_lt_of_le hu hum
      have hlm_pos : 0 < Real.log mid := Real.log_pos hmid_gt1
      have hih := ih hmid_gt1 (List.cons_ne_nil nxt rest') hsort.2
      have hlast : (u :: mid :: nxt :: rest').getLast (List.cons_ne_nil u _) =
          (mid :: nxt :: rest').getLast (List.cons_ne_nil mid _) := by
        simp
      rw [hlast]
      change _ ≤ psi mid * (1 / Real.log u - 1 / Real.log mid) + piUpperChain mid (nxt :: rest')
      have hlog_le : Real.log u ≤ Real.log mid := Real.log_le_log (by linarith) hum
      have hdiff_nonneg : 0 ≤ 1 / Real.log u - 1 / Real.log mid := by
        have : 1 / Real.log mid ≤ 1 / Real.log u := one_div_le_one_div_of_le hlu_pos hlog_le
        linarith
      have hmid_le : theta mid * (1 / Real.log u - 1 / Real.log mid) ≤
          psi mid * (1 / Real.log u - 1 / Real.log mid) :=
        mul_le_mul_of_nonneg_right (theta_le_psi mid) hdiff_nonneg
      have halg : theta mid * (1 / Real.log u - 1 / Real.log mid) =
          theta mid / Real.log u - theta mid / Real.log mid := by ring
      have hsub_eq : (theta mid - theta u) / Real.log u =
          theta mid / Real.log u - theta u / Real.log u := sub_div _ _ _
      linarith

/-- Recursive telescoping upper bound along any sorted list of cuts `u :: cuts` ending at `last`:
`π(⌊last⌋₊) ≤ u + piUpperChain u cuts` (ZERO integrals!). -/
theorem pi_upper_of_cuts {u : ℝ} (hu : 1 < u) {cuts : List ℝ} (hne : cuts ≠ [])
    (hsort : (u :: cuts).Pairwise (· ≤ ·)) :
    (Nat.primeCounting ⌊(u :: cuts).getLast (List.cons_ne_nil u cuts)⌋₊ : ℝ) ≤
      u + piUpperChain u cuts := by
  have h1 := pi_upper_step_chain_aux hu cuts hne hsort
  have h2 := primeCounting_floor_le_self (by linarith : 0 ≤ u)
  have h3 : 0 ≤ theta u / Real.log u :=
    div_nonneg (theta_nonneg u) (le_of_lt (Real.log_pos hu))
  linarith

end GcdOmegaGraphChromaticNumber.Chebyshev
