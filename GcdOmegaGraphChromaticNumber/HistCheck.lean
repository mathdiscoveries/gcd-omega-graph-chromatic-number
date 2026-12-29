/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.PrimeSieve
public import GcdOmegaGraphChromaticNumber.Chebyshev
public import GcdOmegaGraphChromaticNumber.FourClass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Section 7: Pure-kernel histogram check HC (`2^{13} ≤ n / 2^k ≤ 2^{48}`)

The DP verifier uses linear-time list shifts. For `2 ≤ g` and `2 ≤ E_start < E_end`,
a successful `checkHCBlock g E_start E_end aLo aHi` certifies the chromatic upper
bound for `2^E_start ≤ n / 2^k ≤ 2^E_end` with the ratio taken in ℚ.
`HistCerts` covers `[2^13, 2^48]` in two blocks using the following ingredients.
- `PrimeSieve.piFast` for `x ≤ D0 = 524,288`
- `Chebyshev.{pi_lower_524288, pi_upper_524288, pi_lower_1e8, pi_upper_1e8}` above `D0`
- Exact `pow2Lo` / `pow2Hi` tables (`S = 100,000`) verified in `decide +kernel`
- Direct stars-and-bars Finset counting proof of Lemma 7.3 (zero formal power series!)
- Characterization of `V(Q) < 4` (`6` small prefixes) and two-threshold Hall condition (Lemma 7.5).

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.HistCheck

open GcdOmegaGraphChromaticNumber.PrimeSieve
open GcdOmegaGraphChromaticNumber.Chebyshev

/-! ## Section 1: Kernel-reducible `bitLen64`, `piPlus`, `piMinus` (Lemma 7.1) -/

def natMax (a b : ℕ) : ℕ := if a ≤ b then b else a

lemma natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; split_ifs <;> omega

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

def pow64 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  x32 * x32

lemma pow64_eq (x : ℕ) : pow64 x = x ^ 64 := by
  unfold pow64; ring

/-- Structurally recursive binary search for `⌊log_2 y⌋` on `[lo, hi)`. -/
def log2Bin : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, y, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if (1 <<< mid) ≤ y then log2Bin fuel y mid hi
      else log2Bin fuel y lo mid

/-- Exact `⌊log_2 (x^64)⌋` for all `1 ≤ x < 2^64` (100% kernel-reducible). -/
def bitLen64 (x : ℕ) : ℕ := log2Bin 12 (pow64 x) 0 4096

private lemma log2Bin_spec : ∀ (fuel y lo hi : ℕ),
    2 ^ lo ≤ y → y < 2 ^ hi → hi - lo ≤ 2 ^ fuel →
    let b := log2Bin fuel y lo hi
    2 ^ b ≤ y ∧ y < 2 ^ (b + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y lo hi hlo hhi hgap
    simp only [pow_zero] at hgap
    have hhi_le : hi ≤ lo + 1 := by omega
    exact ⟨hlo, lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide : 0 < 2) hhi_le)⟩
  | succ fuel ih =>
    intro y lo hi hlo hhi hgap
    unfold log2Bin
    dsimp only
    split_ifs with hdone hmid
    · exact ⟨hlo, lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide : 0 < 2) hdone)⟩
    · have hsh : 1 <<< ((lo + hi) / 2) = 2 ^ ((lo + hi) / 2) := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hsh] at hmid
      apply ih y ((lo + hi) / 2) hi hmid hhi
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega
    · have hsh : 1 <<< ((lo + hi) / 2) = 2 ^ ((lo + hi) / 2) := by rw [Nat.shiftLeft_eq, one_mul]
      rw [hsh] at hmid
      apply ih y lo ((lo + hi) / 2) hlo (by omega)
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega

lemma bitLen64_spec {x : ℕ} (hx1 : 1 ≤ x) (hx64 : x < 2 ^ 64) :
    2 ^ bitLen64 x ≤ x ^ 64 ∧ x ^ 64 < 2 ^ (bitLen64 x + 1) := by
  unfold bitLen64
  rw [pow64_eq]
  apply log2Bin_spec 12 (x ^ 64) 0 4096
  · exact Nat.one_le_pow 64 x (by omega)
  · calc x ^ 64 < (2 ^ 64) ^ 64 := Nat.pow_lt_pow_left hx64 (by decide)
      _ = 2 ^ 4096 := by rw [← pow_mul]
  · decide

lemma bitLen64_log_bounds {x : ℕ} (hx1 : 1 ≤ x) (hx64 : x < 2 ^ 64) :
    (bitLen64 x : ℝ) * 693147 / 64000000 ≤ Real.log (x : ℝ) ∧
    Real.log (x : ℝ) ≤ ((bitLen64 x + 1 : ℕ) : ℝ) * 693148 / 64000000 := by
  obtain ⟨hlo, hhi⟩ := bitLen64_spec hx1 hx64
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hlo_r : (2 : ℝ) ^ bitLen64 x ≤ (x : ℝ) ^ 64 := by exact_mod_cast hlo
  have hhi_r : (x : ℝ) ^ 64 < (2 : ℝ) ^ (bitLen64 x + 1) := by exact_mod_cast hhi
  have hlog_lo : (bitLen64 x : ℝ) * Real.log 2 ≤ 64 * Real.log (x : ℝ) := by
    have h := Real.log_le_log (by positivity) hlo_r
    rw [Real.log_pow, Real.log_pow] at h
    simpa using h
  have hlog_hi : 64 * Real.log (x : ℝ) ≤ ((bitLen64 x + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (by positivity) (le_of_lt hhi_r)
    rw [Real.log_pow, Real.log_pow] at h
    simpa using h
  have hl2_lo : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  constructor
  · have h1 : (bitLen64 x : ℝ) * 0.693147 ≤ (bitLen64 x : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hl2_lo) (Nat.cast_nonneg _)
    linarith
  · have h1 : ((bitLen64 x + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((bitLen64 x + 1 : ℕ) : ℝ) * 0.693148 :=
      mul_le_mul_of_nonneg_left (le_of_lt hl2_hi) (Nat.cast_nonneg _)
    linarith

/-- Sound upper bound `π^+(x) ≥ π(x)` for all `x < 2^64`. -/
def piPlus (x : ℕ) : ℕ :=
  if x ≤ D0 then piFast x
  else
    let b := bitLen64 x
    let num := if 100000000 ≤ x then 1203 else 1268
    let N := num * x * 64000000
    let D := 1000 * 693147 * b
    (N + D - 1) / D

/-- Sound lower bound `π^-(x) ≤ π(x)` for all `x < 2^64`. -/
def piMinus (x : ℕ) : ℕ :=
  if x ≤ D0 then piFast x
  else
    let b := bitLen64 x
    let num := if 100000000 ≤ x then 921 else 916
    (num * x * 64000000) / (1000 * 693148 * (b + 1))

/-- Lemma 7.1 (upper): `π(x) ≤ piPlus x` for all `x < 2^64`. -/
theorem primeCounting_le_piPlus {x : ℕ} (hx64 : x < 2 ^ 64) :
    Nat.primeCounting x ≤ piPlus x := by
  unfold piPlus
  split_ifs with hD0 h1e8
  · rw [piFast_eq_primeCounting x hD0]
  · have hx1 : 1 ≤ x := by omega
    have hlog := (bitLen64_log_bounds hx1 hx64).1
    have hb_pos : 0 < bitLen64 x := by
      have hspec := (bitLen64_spec hx1 hx64).2
      by_contra h0
      have hb0 : bitLen64 x = 0 := by omega
      rw [hb0] at hspec
      have : (2 : ℕ) ^ 64 ≤ x ^ 64 := Nat.pow_le_pow_left (by omega) 64
      omega
    have hD_pos : 0 < 1000 * 693147 * bitLen64 x := by positivity
    have hcheb := pi_upper_1e8 (x := (x : ℝ)) (by exact_mod_cast h1e8)
    rw [Nat.floor_natCast] at hcheb
    have hden_pos : (0 : ℝ) < (bitLen64 x : ℝ) * 693147 / 64000000 := by positivity
    have hpi_r : (Nat.primeCounting x : ℝ) ≤
        ((1203 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693147 * bitLen64 x : ℕ) : ℝ) := by
      have hstep : (1203 / 1000 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤
          (1203 / 1000 : ℝ) * (x : ℝ) / ((bitLen64 x : ℝ) * 693147 / 64000000) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hlog
      have hrew : (1203 / 1000 : ℝ) * (x : ℝ) / ((bitLen64 x : ℝ) * 693147 / 64000000) =
          ((1203 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693147 * bitLen64 x : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    have hmul_r : (Nat.primeCounting x : ℝ) * ((1000 * 693147 * bitLen64 x : ℕ) : ℝ) ≤
        ((1203 * x * 64000000 : ℕ) : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast hD_pos)).mp hpi_r
    have hmul_n : Nat.primeCounting x * (1000 * 693147 * bitLen64 x) ≤ 1203 * x * 64000000 := by
      exact_mod_cast hmul_r
    rw [Nat.le_div_iff_mul_le hD_pos]
    omega
  · have hx524 : 524288 ≤ x := by unfold D0 at hD0; omega
    have hx1 : 1 ≤ x := by omega
    have hlog := (bitLen64_log_bounds hx1 hx64).1
    have hb_pos : 0 < bitLen64 x := by
      have hspec := (bitLen64_spec hx1 hx64).2
      by_contra h0
      have hb0 : bitLen64 x = 0 := by omega
      rw [hb0] at hspec
      have : (2 : ℕ) ^ 64 ≤ x ^ 64 := Nat.pow_le_pow_left (by omega) 64
      omega
    have hD_pos : 0 < 1000 * 693147 * bitLen64 x := by positivity
    have hcheb := pi_upper_524288 (x := (x : ℝ)) (by exact_mod_cast hx524)
    rw [Nat.floor_natCast] at hcheb
    have hden_pos : (0 : ℝ) < (bitLen64 x : ℝ) * 693147 / 64000000 := by positivity
    have hpi_r : (Nat.primeCounting x : ℝ) ≤
        ((1268 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693147 * bitLen64 x : ℕ) : ℝ) := by
      have hstep : (1268 / 1000 : ℝ) * (x : ℝ) / Real.log (x : ℝ) ≤
          (1268 / 1000 : ℝ) * (x : ℝ) / ((bitLen64 x : ℝ) * 693147 / 64000000) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hlog
      have hrew : (1268 / 1000 : ℝ) * (x : ℝ) / ((bitLen64 x : ℝ) * 693147 / 64000000) =
          ((1268 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693147 * bitLen64 x : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    have hmul_r : (Nat.primeCounting x : ℝ) * ((1000 * 693147 * bitLen64 x : ℕ) : ℝ) ≤
        ((1268 * x * 64000000 : ℕ) : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast hD_pos)).mp hpi_r
    have hmul_n : Nat.primeCounting x * (1000 * 693147 * bitLen64 x) ≤ 1268 * x * 64000000 := by
      exact_mod_cast hmul_r
    rw [Nat.le_div_iff_mul_le hD_pos]
    omega

/-- Lemma 7.1 (lower): `piMinus x ≤ π(x)` for all `x < 2^64`. -/
theorem piMinus_le_primeCounting {x : ℕ} (hx64 : x < 2 ^ 64) :
    piMinus x ≤ Nat.primeCounting x := by
  unfold piMinus
  split_ifs with hD0 h1e8
  · rw [piFast_eq_primeCounting x hD0]
  · have hx1 : 1 ≤ x := by omega
    have hlog := (bitLen64_log_bounds hx1 hx64).2
    have hcheb := pi_lower_1e8 (x := (x : ℝ)) (by exact_mod_cast h1e8)
    rw [Nat.floor_natCast] at hcheb
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hD_pos : 0 < 1000 * 693148 * (bitLen64 x + 1) := by positivity
    have hstep : ((921 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693148 * (bitLen64 x + 1) : ℕ) : ℝ) ≤
        (Nat.primeCounting x : ℝ) := by
      have h1 : (921 / 1000 : ℝ) * (x : ℝ) / (((bitLen64 x + 1 : ℕ) : ℝ) * 693148 / 64000000) ≤
          (921 / 1000 : ℝ) * (x : ℝ) / Real.log (x : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog
      have hrew : (921 / 1000 : ℝ) * (x : ℝ) / (((bitLen64 x + 1 : ℕ) : ℝ) * 693148 / 64000000) =
          ((921 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693148 * (bitLen64 x + 1) : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hfl : ((921 * x * 64000000 / (1000 * 693148 * (bitLen64 x + 1)) : ℕ) : ℝ) ≤
        ((921 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693148 * (bitLen64 x + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hD_pos)]
      exact_mod_cast Nat.div_mul_le_self _ _
    exact_mod_cast le_trans hfl hstep
  · have hx524 : 524288 ≤ x := by unfold D0 at hD0; omega
    have hx1 : 1 ≤ x := by omega
    have hlog := (bitLen64_log_bounds hx1 hx64).2
    have hcheb := pi_lower_524288 (x := (x : ℝ)) (by exact_mod_cast hx524)
    rw [Nat.floor_natCast] at hcheb
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hD_pos : 0 < 1000 * 693148 * (bitLen64 x + 1) := by positivity
    have hstep : ((916 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693148 * (bitLen64 x + 1) : ℕ) : ℝ) ≤
        (Nat.primeCounting x : ℝ) := by
      have h1 : (916 / 1000 : ℝ) * (x : ℝ) / (((bitLen64 x + 1 : ℕ) : ℝ) * 693148 / 64000000) ≤
          (916 / 1000 : ℝ) * (x : ℝ) / Real.log (x : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_pos hlog
      have hrew : (916 / 1000 : ℝ) * (x : ℝ) / (((bitLen64 x + 1 : ℕ) : ℝ) * 693148 / 64000000) =
          ((916 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693148 * (bitLen64 x + 1) : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hfl : ((916 * x * 64000000 / (1000 * 693148 * (bitLen64 x + 1)) : ℕ) : ℝ) ≤
        ((916 * x * 64000000 : ℕ) : ℝ) / ((1000 * 693148 * (bitLen64 x + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hD_pos)]
      exact_mod_cast Nat.div_mul_le_self _ _
    exact_mod_cast le_trans hfl hstep

/-! ## Section 2: Power-of-2 rational bracket tables `pow2Lo` / `pow2Hi` -/

def checkPow2Table (g : ℕ) (aLo aHi : List ℕ) : Bool :=
  decide (0 < g ∧ aLo.length = g ∧ aHi.length = g) &&
  (List.range g).all (fun r =>
    let lo := aLo.getD r 0
    let hi := aHi.getD r 0
    let target := (1 <<< r) * 100000 ^ g
    decide (lo ^ g ≤ target ∧ target ≤ hi ^ g))

def pow2Lo (g : ℕ) (aLo : List ℕ) (j : ℕ) : ℕ :=
  (aLo.getD (j % g) 0 * (1 <<< (j / g))) / 100000

def pow2Hi (g : ℕ) (aHi : List ℕ) (j : ℕ) : ℕ :=
  (aHi.getD (j % g) 0 * (1 <<< (j / g)) + 99999) / 100000

lemma pow2Lo_pow_le {g : ℕ} {aLo aHi : List ℕ}
    (htab : checkPow2Table g aLo aHi = true) (j : ℕ) :
    (pow2Lo g aLo j : ℚ) ^ g ≤ (2 : ℚ) ^ j := by
  unfold checkPow2Table at htab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  rcases htab with ⟨⟨hg, _, _⟩, hall⟩
  set q := j / g
  set r := j % g
  have hr : r < g := Nat.mod_lt j hg
  have hqr : g * q + r = j := Nat.div_add_mod j g
  have hrec := List.all_eq_true.mp hall r (List.mem_range.mpr hr)
  simp only [decide_eq_true_eq] at hrec
  have hsh_r : 1 <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, one_mul]
  have hsh_q : 1 <<< q = 2 ^ q := by rw [Nat.shiftLeft_eq, one_mul]
  have hlo_q : (pow2Lo g aLo j : ℚ) ≤ ((aLo.getD r 0 : ℚ) * (2 : ℚ) ^ q) / 100000 := by
    unfold pow2Lo
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 100000)]
    have : ((aLo.getD r 0 * (1 <<< q)) / 100000) * 100000 ≤ aLo.getD r 0 * 2 ^ q := by
      rw [hsh_q]; exact Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hlo_q g
  have hrhs : (((aLo.getD r 0 : ℚ) * (2 : ℚ) ^ q) / 100000) ^ g ≤ (2 : ℚ) ^ j := by
    rw [div_pow, mul_pow, ← pow_mul, div_le_iff₀ (by positivity)]
    have h1 : ((aLo.getD r 0 : ℚ) ^ g) ≤ (2 : ℚ) ^ r * 100000 ^ g := by
      rw [hsh_r] at hrec; exact_mod_cast hrec.1
    calc (aLo.getD r 0 : ℚ) ^ g * (2 : ℚ) ^ (q * g)
        ≤ ((2 : ℚ) ^ r * 100000 ^ g) * (2 : ℚ) ^ (q * g) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℚ) ^ (g * q + r) * 100000 ^ g := by rw [pow_add, Nat.mul_comm q g]; ring
      _ = (2 : ℚ) ^ j * 100000 ^ g := by rw [hqr]
  exact le_trans hpow hrhs

lemma pow2_le_pow2Hi_pow {g : ℕ} {aLo aHi : List ℕ}
    (htab : checkPow2Table g aLo aHi = true) (j : ℕ) :
    (2 : ℚ) ^ j ≤ (pow2Hi g aHi j : ℚ) ^ g := by
  unfold checkPow2Table at htab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  rcases htab with ⟨⟨hg, _, _⟩, hall⟩
  set q := j / g
  set r := j % g
  have hr : r < g := Nat.mod_lt j hg
  have hqr : g * q + r = j := Nat.div_add_mod j g
  have hrec := List.all_eq_true.mp hall r (List.mem_range.mpr hr)
  simp only [decide_eq_true_eq] at hrec
  have hsh_r : 1 <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, one_mul]
  have hsh_q : 1 <<< q = 2 ^ q := by rw [Nat.shiftLeft_eq, one_mul]
  have hhi_q : ((aHi.getD r 0 : ℚ) * (2 : ℚ) ^ q) / 100000 ≤ (pow2Hi g aHi j : ℚ) := by
    unfold pow2Hi
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 100000)]
    have hnat : aHi.getD r 0 * (1 <<< q) ≤
        ((aHi.getD r 0 * (1 <<< q) + 99999) / 100000) * 100000 := by
      have := Nat.lt_div_mul_add (a := aHi.getD r 0 * (1 <<< q) + 99999) (by decide : 0 < 100000)
      omega
    have hnat' : aHi.getD r 0 * 2 ^ q ≤ ((aHi.getD r 0 * (1 <<< q) + 99999) / 100000) * 100000 := by
      rwa [← hsh_q]
    have hq : ((aHi.getD r 0 * 2 ^ q : ℕ) : ℚ) ≤
        ((((aHi.getD r 0 * (1 <<< q) + 99999) / 100000) * 100000 : ℕ) : ℚ) := by
      exact_mod_cast hnat'
    push_cast at hq
    exact hq
  have hpow := pow_le_pow_left₀ (by positivity) hhi_q g
  have hlhs : (2 : ℚ) ^ j ≤ (((aHi.getD r 0 : ℚ) * (2 : ℚ) ^ q) / 100000) ^ g := by
    rw [div_pow, mul_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    have h1 : (2 : ℚ) ^ r * 100000 ^ g ≤ ((aHi.getD r 0 : ℚ) ^ g) := by
      rw [hsh_r] at hrec; exact_mod_cast hrec.2
    calc (2 : ℚ) ^ j * 100000 ^ g
        = (2 : ℚ) ^ (g * q + r) * 100000 ^ g := by rw [hqr]
      _ = ((2 : ℚ) ^ r * 100000 ^ g) * (2 : ℚ) ^ (q * g) := by rw [pow_add, Nat.mul_comm q g]; ring
      _ ≤ (aHi.getD r 0 : ℚ) ^ g * (2 : ℚ) ^ (q * g) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  exact le_trans hlhs hpow

/-! ## Section 3: DP with linear-time list shifts and stars-and-bars counting (Lemmas 7.2–7.3) -/

/-- Linear-time `acc[t] + (if shiftBy ≤ t then c * src[t - shiftBy] else 0)`. -/
def addScaledShiftGo (c : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], _ => []
  | 0, a :: as, s :: ss => (a + c * s) :: addScaledShiftGo c 0 as ss
  | 0, a :: as, [] => a :: as
  | k + 1, a :: as, ss => a :: addScaledShiftGo c k as ss

def addScaledShift (c shiftBy : ℕ) (acc src : List ℕ) : List ℕ :=
  addScaledShiftGo c shiftBy acc src

private lemma addScaledShiftGo_length (c : ℕ) :
    ∀ (k : ℕ) (acc src : List ℕ), (addScaledShiftGo c k acc src).length = acc.length := by
  intro k acc
  induction acc generalizing k with
  | nil => intro _; simp [addScaledShiftGo]
  | cons a as ih =>
    intro src
    cases k with
    | zero =>
      cases src with
      | nil => simp [addScaledShiftGo]
      | cons s ss => simp [addScaledShiftGo, ih 0 ss]
    | succ k' => simp [addScaledShiftGo, ih k' src]

private lemma addScaledShiftGo_getD (c : ℕ) :
    ∀ (k t : ℕ) (acc src : List ℕ),
      t < acc.length →
      (addScaledShiftGo c k acc src).getD t 0 =
        acc.getD t 0 + (if k ≤ t then c * src.getD (t - k) 0 else 0) := by
  intro k t acc
  induction acc generalizing k t with
  | nil => intro _ ht; simp at ht
  | cons a as ih =>
    intro src ht
    cases k with
    | zero =>
      cases src with
      | nil => simp [addScaledShiftGo]
      | cons s ss =>
        cases t with
        | zero => simp [addScaledShiftGo]
        | succ t' =>
          simp only [addScaledShiftGo, List.getD_cons_succ, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          have h := ih 0 t' ss (by simp at ht; omega)
          simpa using h
    | succ k' =>
      cases t with
      | zero => simp [addScaledShiftGo]
      | succ t' =>
        simp only [addScaledShiftGo, List.getD_cons_succ]
        have h := ih k' t' src (by simp at ht; omega)
        rw [h]
        have hiff : k' + 1 ≤ t' + 1 ↔ k' ≤ t' := by omega
        have hsub : t' + 1 - (k' + 1) = t' - k' := by omega
        simp only [hiff, hsub]

/-- Multiply polynomial `aOld` (length `tlim + 1`) by `(1 - z^b)^{-mb}` mod `z^{tlim + 1}`. -/
def applyMBLoop (b mb tlim : ℕ) (aOld : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, i, binom, shift, acc =>
    if tlim < shift then acc
    else
      let acc' := addScaledShift binom shift acc aOld
      let i' := i + 1
      let binom' := binom * (mb + i' - 1) / i'
      applyMBLoop b mb tlim aOld fuel i' binom' (shift + b) acc'

def applyMB (b mb tlim : ℕ) (aOld : List ℕ) : List ℕ :=
  if mb == 0 then aOld
  else applyMBLoop b mb tlim aOld (tlim / b + 1) 1 mb b aOld

def zipSub : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a - b) :: zipSub as bs
  | _, _ => []

private lemma zipSub_length : ∀ (a b : List ℕ), a.length = b.length → (zipSub a b).length = a.length := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp [zipSub] at h ⊢
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons y ys => simp [zipSub, ih ys (by simp at h; omega)]

private lemma zipSub_getD : ∀ (a b : List ℕ) (t : ℕ), t < a.length → a.length = b.length →
    (zipSub a b).getD t 0 = a.getD t 0 - b.getD t 0 := by
  intro a
  induction a with
  | nil => intro _ _ ht; simp at ht
  | cons x xs ih =>
    intro b t ht hlen
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      cases t with
      | zero => simp [zipSub]
      | succ t' =>
        simp only [zipSub, List.getD_cons_succ]
        exact ih ys t' (by simp at ht; omega) (by simp at hlen; omega)

def prefixSumsGo : ℕ → List ℕ → List ℕ
  | _, [] => []
  | acc, x :: xs =>
    let acc' := acc + x
    acc' :: prefixSumsGo acc' xs

def prefixSums (L : List ℕ) : List ℕ := prefixSumsGo 0 L

private lemma prefixSumsGo_length : ∀ (acc : ℕ) (L : List ℕ), (prefixSumsGo acc L).length = L.length := by
  intro acc L
  induction L generalizing acc with
  | nil => simp [prefixSumsGo]
  | cons x xs ih => simp [prefixSumsGo, ih]

private lemma prefixSumsGo_getD : ∀ (L : List ℕ) (acc j : ℕ), j < L.length →
    (prefixSumsGo acc L).getD j 0 = acc + ∑ i ∈ Finset.range (j + 1), L.getD i 0 := by
  intro L
  induction L with
  | nil => intro _ _ hj; simp at hj
  | cons x xs ih =>
    intro acc j hj
    cases j with
    | zero => simp [prefixSumsGo]
    | succ j' =>
      simp only [prefixSumsGo, List.getD_cons_succ]
      rw [ih (acc + x) j' (by simp at hj; omega)]
      conv_rhs => rw [Finset.sum_range_succ']
      have h0 : (x :: xs).getD 0 0 = x := rfl
      have hsum : ∑ i ∈ Finset.range (j' + 1), (x :: xs).getD (i + 1) 0 =
          ∑ i ∈ Finset.range (j' + 1), xs.getD i 0 := rfl
      rw [h0, hsum]
      omega

/-- Exact surrogate rank upper bound `U_b` defined recursively. -/
def UVal (g : ℕ) (aHi : List ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => natMax (UVal g aHi b) (piPlus (pow2Hi g aHi (g + b + 2) - 1) - 1)

lemma UVal_mono (g : ℕ) (aHi : List ℕ) : ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → UVal g aHi b₁ ≤ UVal g aHi b₂ := by
  intro b₁ b₂ h
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    change UVal g aHi b₁ ≤ natMax (UVal g aHi m) (piPlus (pow2Hi g aHi (g + m + 2) - 1) - 1)
    rw [natMax_eq_max]
    exact le_trans ih (le_max_left _ _)

/-- DP state step over `b = 1..bmax` producing `histAdd` of length `Jmax + 1`. -/
def dpLoop (g Jmax : ℕ) (aHi : List ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _, histAdd => histAdd
  | rem + 1, b, uPrev, a, histAdd =>
    let ub := pow2Hi g aHi (g + b + 1) - 1
    let uCur := natMax uPrev (piPlus ub - 1)
    let mb := uCur - uPrev
    let tlim := Jmax - 2 * g - b
    let aOld := a.take (tlim + 1)
    let aNew := applyMB b mb tlim aOld
    let histAdd' :=
      if mb == 0 then histAdd
      else
        let diff := (zipSub aNew aOld).drop b
        let contrib := match diff with
          | [] => []
          | d0 :: ds => (d0 - mb) :: ds
        addScaledShift 1 (2 * b + 2 * g) histAdd contrib
    dpLoop g Jmax aHi rem (b + 1) uCur aNew histAdd'

/-- Compute `hist[0..Jmax]` using the exact DP recurrence. -/
def computeHist (g Jmax : ℕ) (aHi : List ℕ) : List ℕ :=
  let bmax := (Jmax - 2 * g) / 2
  let a0 := 1 :: List.replicate (Jmax - 2 * g) 0
  let h0 := List.replicate (Jmax + 1) 0
  prefixSums (dpLoop g Jmax aHi bmax 1 0 a0 h0)

/-! ### Stars-and-bars and DP correctness proof (Lemma 7.3) -/

private lemma binom_step_eq (mb i : ℕ) (hmb : 1 ≤ mb) (hi : 1 ≤ i) :
    (mb + (i - 1) - 1).choose (i - 1) * (mb + i - 1) / i = (mb + i - 1).choose i := by
  have h1 : (mb + i - 1).choose i * i = (mb + (i - 1) - 1).choose (i - 1) * (mb + i - 1) := by
    have hsucc : mb + i - 1 = (mb + (i - 1) - 1) + 1 := by omega
    have hisucc : i = (i - 1) + 1 := by omega
    have hbase := Nat.add_one_mul_choose_eq (mb + (i - 1) - 1) (i - 1)
    rw [← hsucc, ← hisucc] at hbase
    linarith
  rw [← h1, Nat.mul_div_cancel _ (by omega)]

private lemma applyMBLoop_spec {b mb tlim : ℕ} (hb : 1 ≤ b) (hmb : 1 ≤ mb)
    (aOld : List ℕ) (_hlen : aOld.length = tlim + 1) :
    ∀ (fuel i shift : ℕ) (acc : List ℕ),
      acc.length = tlim + 1 →
      shift = i * b →
      1 ≤ i →
      tlim < (i + fuel) * b →
      (applyMBLoop b mb tlim aOld fuel i ((mb + i - 1).choose i) shift acc).length = tlim + 1 ∧
      ∀ t ≤ tlim,
        (applyMBLoop b mb tlim aOld fuel i ((mb + i - 1).choose i) shift acc).getD t 0 =
          acc.getD t 0 +
          ∑ j ∈ Finset.Ico i (t / b + 1), (mb + j - 1).choose j * aOld.getD (t - j * b) 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i shift acc hacc hsh hi hlim
    simp only [applyMBLoop, Nat.add_zero] at hlim ⊢
    refine ⟨hacc, fun t ht => ?_⟩
    have hemp : Finset.Ico i (t / b + 1) = ∅ := by
      rw [Finset.Ico_eq_empty_iff]
      have : t / b * b ≤ t := Nat.div_mul_le_self t b
      nlinarith
    simp [hemp]
  | succ fuel ih =>
    intro i shift acc hacc hsh hi hlim
    unfold applyMBLoop
    split_ifs with hstop
    · refine ⟨hacc, fun t ht => ?_⟩
      have hemp : Finset.Ico i (t / b + 1) = ∅ := by
        rw [Finset.Ico_eq_empty_iff]
        have : t / b * b ≤ t := Nat.div_mul_le_self t b
        nlinarith
      simp [hemp]
    · set acc' := addScaledShift ((mb + i - 1).choose i) shift acc aOld
      have hacc' : acc'.length = tlim + 1 := by
        dsimp only [acc', addScaledShift]; rw [addScaledShiftGo_length, hacc]
      have hbin_next : (mb + i - 1).choose i * (mb + (i + 1) - 1) / (i + 1) =
          (mb + (i + 1) - 1).choose (i + 1) := by
        have := binom_step_eq mb (i + 1) hmb (by omega)
        simpa using this
      dsimp only
      rw [hbin_next]
      have hrec := ih (i + 1) (shift + b) acc' hacc' (by rw [hsh]; ring) (by omega)
        (by rwa [show i + 1 + fuel = i + (fuel + 1) by omega])
      refine ⟨hrec.1, fun t ht => ?_⟩
      rw [hrec.2 t ht]
      have hget : acc'.getD t 0 = acc.getD t 0 +
          if shift ≤ t then (mb + i - 1).choose i * aOld.getD (t - shift) 0 else 0 := by
        dsimp only [acc', addScaledShift]
        exact addScaledShiftGo_getD _ shift t acc aOld (by omega)
      rw [hget]
      by_cases hle : shift ≤ t
      · simp only [hle, ↓reduceIte]
        have hi_lt : i < t / b + 1 := by
          have : i ≤ t / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [← hsh]; exact hle)
          omega
        have hIco : Finset.Ico i (t / b + 1) = insert i (Finset.Ico (i + 1) (t / b + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), hsh]
        omega
      · simp only [hle, ↓reduceIte, Nat.add_zero]
        have hi_ge : t / b + 1 ≤ i := by
          by_contra hlt
          have h1 : i ≤ t / b := by omega
          have h2 : i * b ≤ t := (Nat.le_div_iff_mul_le (by omega)).mp h1
          omega
        have h1 : Finset.Ico i (t / b + 1) = ∅ := Finset.Ico_eq_empty_iff.mpr (by omega)
        have h2 : Finset.Ico (i + 1) (t / b + 1) = ∅ := Finset.Ico_eq_empty_iff.mpr (by omega)
        simp [h1, h2]

lemma applyMB_spec {b mb tlim : ℕ} (hb : 1 ≤ b) (aOld : List ℕ) (hlen : aOld.length = tlim + 1) :
    (applyMB b mb tlim aOld).length = tlim + 1 ∧
    ∀ t ≤ tlim,
      (applyMB b mb tlim aOld).getD t 0 =
        if mb = 0 then aOld.getD t 0
        else ∑ j ∈ Finset.range (t / b + 1), (mb + j - 1).choose j * aOld.getD (t - j * b) 0 := by
  unfold applyMB
  by_cases hmb0 : mb = 0
  · simp only [beq_iff_eq.mpr hmb0, ↓reduceIte]
    exact ⟨hlen, fun t _ => by simp [hmb0]⟩
  · simp only [beq_false_of_ne hmb0, Bool.false_eq_true, ↓reduceIte]
    have hmb1 : 1 ≤ mb := by omega
    have hcho1 : (mb + 1 - 1).choose 1 = mb := by simp
    have hlim : tlim < (1 + (tlim / b + 1)) * b := by
      have := Nat.lt_div_mul_add (a := tlim) (by omega : 0 < b)
      nlinarith
    have h := applyMBLoop_spec hb hmb1 aOld hlen (tlim / b + 1) 1 b aOld hlen (by ring) le_rfl hlim
    rw [hcho1] at h
    refine ⟨h.1, fun t ht => ?_⟩
    simp only [hmb0, ↓reduceIte]
    rw [h.2 t ht]
    have hrange : Finset.range (t / b + 1) = insert 0 (Finset.Ico 1 (t / b + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have : 0 < t / b + 1 := Nat.succ_pos _
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp

/-- Stars-and-bars: number of `m`-tuples of naturals summing to `i` equals `(m + i - 1).choose i`
for `m ≥ 1`. -/
private lemma card_weakComp (m : ℕ) (hm : 1 ≤ m) :
    ∀ i : ℕ,
      ((Finset.univ : Finset (Fin m → Fin (i + 1))).filter
        (fun f => ∑ j : Fin m, (f j).val = i)).card = (m + i - 1).choose i := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro i
    by_cases hm0 : m = 0
    · subst hm0
      have hcard : ((Finset.univ : Finset (Fin 1 → Fin (i + 1))).filter
          (fun f => ∑ j : Fin 1, (f j).val = i)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ => ⟨i, by omega⟩, ?_⟩
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.sum_univ_one]
        constructor
        · intro h; funext j; fin_cases j; exact Fin.ext h
        · rintro rfl; rfl
      rw [hcard]; simp
    · have hm1 : 1 ≤ m := by omega
      -- Partition by value `k = (f 0).val ∈ 0..i`; remaining `m` entries sum to `i - k`
      let S := (Finset.univ : Finset (Fin (m + 1) → Fin (i + 1))).filter
        (fun f => ∑ j : Fin (m + 1), (f j).val = i)
      have hpart : S.card = ∑ k ∈ Finset.range (i + 1),
          (S.filter (fun f => (f 0).val = k)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext f
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun hf => ⟨(f 0).val, (f 0).isLt, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
        · intro k₁ _ k₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro f h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hfib : ∀ k ∈ Finset.range (i + 1),
          (S.filter (fun f => (f 0).val = k)).card = (m + (i - k) - 1).choose (i - k) := by
        intro k hk
        have hk_le : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← ih hm1 (i - k)]
        apply Finset.card_bij (fun f hf => fun j : Fin m =>
          ⟨(f j.succ).val, by
            have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
            have hf0 := (Finset.mem_filter.mp hf).2
            rw [Fin.sum_univ_succ] at hsum
            have hle : (f j.succ).val ≤ ∑ r : Fin m, (f r.succ).val :=
              Finset.single_le_sum (f := fun r : Fin m => (f r.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega⟩)
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hf0 := (Finset.mem_filter.mp hf).2
          rw [Fin.sum_univ_succ] at hsum
          omega
        · intro f₁ hf₁ f₂ hf₂ heq
          funext j
          refine Fin.cases ?_ (fun r => ?_) j
          · exact Fin.ext ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
          · have h := congrFun heq r
            exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro g hg
          have hg_sum := (Finset.mem_filter.mp hg).2
          refine ⟨Fin.cons ⟨k, by omega⟩ (fun r => ⟨(g r).val, by have := (g r).isLt; omega⟩), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
              Fin.cons_zero, Fin.cons_succ]
            exact ⟨by omega, trivial⟩
          · funext r; simp [Fin.cons_succ]
      rw [hpart, Finset.sum_congr rfl hfib]
      -- Hockey-stick identity: ∑_{k=0}^i (m + (i-k) - 1).choose (i-k) = (m + i).choose i
      have hrev : ∑ k ∈ Finset.range (i + 1), (m + (i - k) - 1).choose (i - k) =
          ∑ r ∈ Finset.range (i + 1), (m + r - 1).choose r := by
        apply Finset.sum_bij (fun k _ => i - k)
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_range] at hk₁ hk₂; omega
        · intro r hr; simp only [Finset.mem_range] at hr
          exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hrev]
      clear * - hm1
      induction i with
      | zero => simp
      | succ i ihi =>
        rw [Finset.sum_range_succ, ihi]
        have h1 : m + (i + 1) - 1 = m + i := by omega
        have h2 : m + 1 + (i + 1) - 1 = (m + i) + 1 := by omega
        have h3 : m + 1 + i - 1 = m + i := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ, Nat.add_comm]

/-- Weight function `ω(r) = min {b | r ≤ UVal g aHi b}` for `r ∈ 1..UVal g aHi bmax`. -/
def rankWeight (g : ℕ) (aHi : List ℕ) (bmax r : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, b => b
    | fuel + 1, b => if r ≤ UVal g aHi b then b else go fuel (b + 1)
  go bmax 0

private lemma rankWeight_go_spec (g : ℕ) (aHi : List ℕ) (r : ℕ) :
    ∀ (fuel b : ℕ),
      (∀ k < b, UVal g aHi k < r) →
      r ≤ UVal g aHi (b + fuel) →
      let w := rankWeight.go g aHi r fuel b
      b ≤ w ∧ w ≤ b + fuel ∧ r ≤ UVal g aHi w ∧ ∀ k < w, UVal g aHi k < r := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hlt hle
    simp only [rankWeight.go, Nat.add_zero] at hle ⊢
    exact ⟨le_rfl, le_rfl, hle, hlt⟩
  | succ fuel ih =>
    intro b hlt hle
    unfold rankWeight.go
    split_ifs with hcur
    · exact ⟨le_rfl, by omega, hcur, hlt⟩
    · have hlt' : ∀ k < b + 1, UVal g aHi k < r := by
        intro k hk
        by_cases hkb : k < b
        · exact hlt k hkb
        · have : k = b := by omega
          subst this; omega
      have hrec := ih (b + 1) hlt' (by rw [show b + 1 + fuel = b + (fuel + 1) by omega]; exact hle)
      exact ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2⟩

lemma rankWeight_spec {g bmax r : ℕ} {aHi : List ℕ} (hr1 : 1 ≤ r) (hrU : r ≤ UVal g aHi bmax) :
    1 ≤ rankWeight g aHi bmax r ∧ rankWeight g aHi bmax r ≤ bmax ∧
    r ≤ UVal g aHi (rankWeight g aHi bmax r) ∧
    ∀ k < rankWeight g aHi bmax r, UVal g aHi k < r := by
  have h := rankWeight_go_spec g aHi r bmax 0 (fun k hk => by omega) (by simpa using hrU)
  change 0 ≤ rankWeight g aHi bmax r ∧ rankWeight g aHi bmax r ≤ 0 + bmax ∧
    r ≤ UVal g aHi (rankWeight g aHi bmax r) ∧
    ∀ k < rankWeight g aHi bmax r, UVal g aHi k < r at h
  have hpos : 1 ≤ rankWeight g aHi bmax r := by
    by_contra h0
    have hw0 : rankWeight g aHi bmax r = 0 := by omega
    have hle := h.2.2.1
    rw [hw0] at hle; simp [UVal] at hle; omega
  exact ⟨hpos, by omega, h.2.2.1, h.2.2.2⟩

lemma rankWeight_le_iff {g bmax r b : ℕ} {aHi : List ℕ}
    (hr1 : 1 ≤ r) (hrU : r ≤ UVal g aHi bmax) (_hb : b ≤ bmax) :
    rankWeight g aHi bmax r ≤ b ↔ r ≤ UVal g aHi b := by
  have h := rankWeight_spec hr1 hrU
  constructor
  · intro hle; exact le_trans h.2.2.1 (UVal_mono g aHi hle)
  · intro hle
    by_contra hgt
    have := h.2.2.2 b (by omega)
    omega

/-- Finite set of rank-multiplicity maps `c : Fin (UVal g aHi b) → ℕ` with total weight `t`. -/
noncomputable def rankMultisets (g bmax b t : ℕ) (aHi : List ℕ) :
    Finset (Fin (UVal g aHi b) → Fin (t + 1)) :=
  Finset.univ.filter (fun c =>
    ∑ r : Fin (UVal g aHi b), (c r).val * rankWeight g aHi bmax (r.val + 1) = t)

/-- Key DP counting invariant: `(rankMultisets g bmax b t aHi).card` satisfies the exact DP recurrence! -/
private lemma card_rankMultisets_zero (g bmax : ℕ) (aHi : List ℕ) (t : ℕ) :
    (rankMultisets g bmax 0 t aHi).card = if t = 0 then 1 else 0 := by
  change (Finset.univ.filter (fun c : Fin 0 → Fin (t + 1) =>
    ∑ r : Fin 0, (c r).val * rankWeight g aHi bmax (r.val + 1) = t)).card = _
  have hsum0 : ∀ c : Fin 0 → Fin (t + 1),
      ∑ r : Fin 0, (c r).val * rankWeight g aHi bmax (r.val + 1) = 0 := fun _ => by simp
  simp only [hsum0]
  split_ifs with ht
  · subst ht
    rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, pow_zero]
  · have hne : (0 : ℕ) ≠ t := Ne.symm ht
    simp [hne]

private lemma card_rankMultisets_succ {g bmax b : ℕ} {aHi : List ℕ} (hb : b + 1 ≤ bmax) (t : ℕ) :
    let mb := UVal g aHi (b + 1) - UVal g aHi b
    (rankMultisets g bmax (b + 1) t aHi).card =
      if mb = 0 then (rankMultisets g bmax b t aHi).card
      else ∑ i ∈ Finset.range (t / (b + 1) + 1),
        (mb + i - 1).choose i * (rankMultisets g bmax b (t - i * (b + 1)) aHi).card := by
  set U0 := UVal g aHi b
  set U1 := UVal g aHi (b + 1)
  have hU_le : U0 ≤ U1 := UVal_mono g aHi (Nat.le_succ b)
  set mb := U1 - U0
  have hU_eq : U0 + mb = U1 := Nat.add_sub_of_le hU_le
  -- Every new rank r ∈ [U0, U1) has `rankWeight (r + 1) = b + 1`!
  have hw_new : ∀ r : ℕ, U0 ≤ r → r < U1 → rankWeight g aHi bmax (r + 1) = b + 1 := by
    intro r hr0 hr1
    have hrU : r + 1 ≤ UVal g aHi bmax := le_trans hr1 (UVal_mono g aHi hb)
    have hle := (rankWeight_le_iff (by omega) hrU hb).mpr hr1
    have hgt : ¬ rankWeight g aHi bmax (r + 1) ≤ b := by
      rw [rankWeight_le_iff (by omega) hrU (by omega)]; omega
    omega
  by_cases hmb0 : mb = 0
  · simp only [hmb0, ↓reduceIte]
    have hUeq : U1 = U0 := by omega
    apply Finset.card_bij (fun c _ => fun r : Fin U0 => c ⟨r.val, by omega⟩)
    · intro c hc
      simp only [rankMultisets, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      let e : Fin U1 ≃ Fin U0 := finCongr hUeq
      have hsum : ∑ r : Fin U0, (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1) =
          ∑ r : Fin U1, (c r).val * rankWeight g aHi bmax (r.val + 1) := by
        rw [← Equiv.sum_comp e.symm]
        apply Finset.sum_congr rfl; intro r _
        have hfin : (⟨r.val, by omega⟩ : Fin U1) = e.symm r := Fin.ext (by simp [e])
        rw [hfin]; simp [e]
      rw [hsum, hc]
    · intro c₁ _ c₂ _ heq
      funext r
      have := congrFun heq ⟨r.val, by omega⟩
      simpa using this
    · intro f hf
      refine ⟨fun r : Fin U1 => f ⟨r.val, by omega⟩, ?_, by funext r; rfl⟩
      simp only [rankMultisets, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      let e : Fin U1 ≃ Fin U0 := finCongr hUeq
      have hsum : ∑ r : Fin U1, (f ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1) =
          ∑ r : Fin U0, (f r).val * rankWeight g aHi bmax (r.val + 1) := by
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl; intro r _
        have hfin : (⟨r.val, by omega⟩ : Fin U0) = e r := Fin.ext (by simp [e])
        rw [hfin]; simp [e]
      rw [hsum, hf]
  · simp only [hmb0, ↓reduceIte]
    have hmb1 : 1 ≤ mb := by omega
    -- Partition `rankMultisets (b + 1) t` by `i = ∑_{j : Fin mb} (c (U0 + j)).val ∈ 0 .. t/(b+1)`
    set S := rankMultisets g bmax (b + 1) t aHi
    let newSum : (Fin U1 → Fin (t + 1)) → ℕ :=
      fun c => ∑ j : Fin mb, (c ⟨U0 + j.val, by omega⟩).val
    have hsplit_sum : ∀ c : Fin U1 → Fin (t + 1),
        (∑ r : Fin U1, (c r).val * rankWeight g aHi bmax (r.val + 1)) =
        (∑ r : Fin U0, (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1)) +
        newSum c * (b + 1) := by
      intro c
      have h1 : (∑ r : Fin U1, (c r).val * rankWeight g aHi bmax (r.val + 1)) =
          (∑ r : Fin U0, (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1)) +
          (∑ j : Fin mb, (c ⟨U0 + j.val, by omega⟩).val *
            rankWeight g aHi bmax (U0 + j.val + 1)) := by
        let hcast : Fin U1 ≃ Fin (U0 + mb) := finCongr hU_eq.symm
        rw [← Equiv.sum_comp hcast.symm, Fin.sum_univ_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply Finset.sum_congr rfl; intro r _
          have hfin : hcast.symm (Fin.castAdd mb r) = ⟨r.val, by omega⟩ := Fin.ext (by simp [hcast])
          rw [hfin]
        · apply Finset.sum_congr rfl; intro j _
          have hfin : hcast.symm (Fin.natAdd U0 j) = ⟨U0 + j.val, by omega⟩ := Fin.ext (by simp [hcast])
          rw [hfin]
      rw [h1]
      congr 1
      have h2 : ∑ j : Fin mb, (c ⟨U0 + j.val, by omega⟩).val *
          rankWeight g aHi bmax (U0 + j.val + 1) =
          ∑ j : Fin mb, (c ⟨U0 + j.val, by omega⟩).val * (b + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hw_new (U0 + j.val) (by omega) (by omega)]
      rw [h2, ← Finset.sum_mul]
    have hpart : S.card = ∑ i ∈ Finset.range (t / (b + 1) + 1),
        (S.filter (fun c => newSum c = i)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext c
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hc
          have htot := (Finset.mem_filter.mp hc).2
          rw [hsplit_sum c] at htot
          have hi_le : newSum c ≤ t / (b + 1) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          exact ⟨newSum c, by omega, hc, rfl⟩
        · rintro ⟨_, _, hc, _⟩; exact hc
      · intro i₁ _ i₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i * (b + 1) ≤ t :=
      (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    -- Biject `S.filter (newSum c = i)` with `weakComp mb i × rankMultisets b (t - i*(b+1))`
    rw [← card_weakComp mb hmb1 i, ← Finset.card_product]
    apply Finset.card_bij (fun c hc =>
      (fun j : Fin mb => ⟨(c ⟨U0 + j.val, by omega⟩).val, by
          have hns := (Finset.mem_filter.mp hc).2
          have hle : (c ⟨U0 + j.val, by omega⟩).val ≤ newSum c :=
            Finset.single_le_sum (f := fun j : Fin mb => (c ⟨U0 + j.val, by omega⟩).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega⟩,
       fun r : Fin U0 => ⟨(c ⟨r.val, by omega⟩).val, by
          have htot := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          have hns := (Finset.mem_filter.mp hc).2
          rw [hsplit_sum c, hns] at htot
          have hw1 : 1 ≤ rankWeight g aHi bmax (r.val + 1) :=
            (rankWeight_spec (by omega) (le_trans r.isLt (UVal_mono g aHi (by omega)))).1
          have hle : (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1) ≤
              ∑ q : Fin U0, (c ⟨q.val, by omega⟩).val * rankWeight g aHi bmax (q.val + 1) :=
            Finset.single_le_sum
              (f := fun q : Fin U0 => (c ⟨q.val, by omega⟩).val * rankWeight g aHi bmax (q.val + 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          have hmul : (c ⟨r.val, by omega⟩).val ≤
              (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1) :=
            Nat.le_mul_of_pos_right _ hw1
          omega⟩))
    · intro c hc
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, rankMultisets]
      have htot := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      have hns := (Finset.mem_filter.mp hc).2
      rw [hsplit_sum c, hns] at htot
      dsimp only [newSum] at hns
      refine ⟨hns, ?_⟩
      change ∑ r : Fin U0, (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1) =
        t - i * (b + 1)
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext r
      by_cases hr : r.val < U0
      · have := congrArg Fin.val (congrFun h2 ⟨r.val, hr⟩)
        exact Fin.ext (by simpa using this)
      · have := congrArg Fin.val (congrFun h1 ⟨r.val - U0, by omega⟩)
        have hidx : (⟨U0 + (r.val - U0), by omega⟩ : Fin U1) = r := Fin.ext (by dsimp only; omega)
        exact Fin.ext (by simpa [hidx] using this)
    · rintro ⟨fnew, fold⟩ hmem
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, rankMultisets] at hmem
      rcases hmem with ⟨hfnew, hfold⟩
      let c : Fin U1 → Fin (t + 1) := fun r =>
        if h : r.val < U0 then ⟨(fold ⟨r.val, h⟩).val, by have := (fold ⟨r.val, h⟩).isLt; omega⟩
        else ⟨(fnew ⟨r.val - U0, by omega⟩).val, by
          have := (fnew ⟨r.val - U0, by omega⟩).isLt; nlinarith⟩
      have hc_old : ∀ r : Fin U0, (c ⟨r.val, by omega⟩).val = (fold r).val := by
        intro r; simp [c, r.isLt]
      have hc_new : ∀ j : Fin mb, (c ⟨U0 + j.val, by omega⟩).val = (fnew j).val := by
        intro j
        have hnot : ¬ (U0 + j.val < U0) := by omega
        simp [c, hnot]
      refine ⟨c, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rankMultisets]
        have hns : newSum c = i := by
          dsimp only [newSum]
          have : ∑ j : Fin mb, (c ⟨U0 + j.val, by omega⟩).val = ∑ j : Fin mb, (fnew j).val :=
            Finset.sum_congr rfl (fun j _ => hc_new j)
          rw [this, hfnew]
        have hsum_old : ∑ r : Fin U0, (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1) =
            t - i * (b + 1) := by
          have : ∑ r : Fin U0, (c ⟨r.val, by omega⟩).val * rankWeight g aHi bmax (r.val + 1) =
              ∑ r : Fin U0, (fold r).val * rankWeight g aHi bmax (r.val + 1) :=
            Finset.sum_congr rfl (fun r _ => by rw [hc_old r])
          rw [this, hfold]
        refine ⟨?_, hns⟩
        rw [hsplit_sum c, hns, hsum_old]; omega
      · ext r
        · simp [hc_new]
        · simp [hc_old]

/-- Number of multisets of ranks with `|M| ≥ 2`, `max ω(M) = b`, and `∑ ω(M) = t`. -/
noncomputable def maxWeightCount (g bmax b t : ℕ) (aHi : List ℕ) : ℕ :=
  if b = 0 ∨ t < b then 0
  else
    let diff := (rankMultisets g bmax b t aHi).card - (rankMultisets g bmax (b - 1) t aHi).card
    if t = b then diff - (UVal g aHi b - UVal g aHi (b - 1)) else diff

private lemma dpLoop_spec {g Jmax : ℕ} {aHi : List ℕ} (_hJ : 2 * g ≤ Jmax) :
    let bmax := (Jmax - 2 * g) / 2
    ∀ (rem b : ℕ) (a histAdd : List ℕ),
      1 ≤ b →
      b + rem = bmax + 1 →
      a.length = Jmax - 2 * g - (b - 1) + 1 →
      (∀ t ≤ Jmax - 2 * g - (b - 1),
        a.getD t 0 = (rankMultisets g bmax (b - 1) t aHi).card) →
      histAdd.length = Jmax + 1 →
      (dpLoop g Jmax aHi rem b (UVal g aHi (b - 1)) a histAdd).length = Jmax + 1 ∧
      ∀ j ≤ Jmax,
        (dpLoop g Jmax aHi rem b (UVal g aHi (b - 1)) a histAdd).getD j 0 =
          histAdd.getD j 0 +
          ∑ b' ∈ Finset.Ico b (bmax + 1),
            if 2 * b' + 2 * g ≤ j ∧ j - 2 * g - b' ≤ Jmax - 2 * g - b' then
              maxWeightCount g bmax b' (j - 2 * g - b') aHi
            else 0 := by
  intro bmax rem
  induction rem with
  | zero =>
    intro b a histAdd hb hbr ha_len ha_eq hh_len
    simp only [dpLoop]
    refine ⟨hh_len, fun j _ => ?_⟩
    have hemp : Finset.Ico b (bmax + 1) = ∅ := Finset.Ico_eq_empty_iff.mpr (by omega)
    simp [hemp]
  | succ rem ih =>
    intro b a histAdd hb hbr ha_len ha_eq hh_len
    unfold dpLoop
    dsimp only
    set ub := pow2Hi g aHi (g + b + 1) - 1
    have hUcur : natMax (UVal g aHi (b - 1)) (piPlus ub - 1) = UVal g aHi b := by
      cases b with
      | zero => omega
      | succ b' =>
        have harg : g + b' + 2 = g + (b' + 1) + 1 := by omega
        change natMax (UVal g aHi b') (piPlus (pow2Hi g aHi (g + (b' + 1) + 1) - 1) - 1) =
          natMax (UVal g aHi b') (piPlus (pow2Hi g aHi (g + b' + 2) - 1) - 1)
        rw [harg]
    rw [hUcur]
    set mb := UVal g aHi b - UVal g aHi (b - 1)
    set tlim := Jmax - 2 * g - b
    set aOld := a.take (tlim + 1)
    have haOld_len : aOld.length = tlim + 1 := by
      dsimp only [aOld]; rw [List.length_take]; omega
    have haOld_eq : ∀ t ≤ tlim, aOld.getD t 0 = (rankMultisets g bmax (b - 1) t aHi).card := by
      intro t ht
      dsimp only [aOld]
      rw [getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
        ← getD_eq_getElem a 0 (by omega)]
      exact ha_eq t (by omega)
    set aNew := applyMB b mb tlim aOld
    have haNew_spec := applyMB_spec (mb := mb) hb aOld haOld_len
    have haNew_len : aNew.length = tlim + 1 := haNew_spec.1
    have hdrop_getD : ∀ (L : List ℕ) (k i : ℕ), (L.drop k).getD i 0 = L.getD (k + i) 0 := by
      intro L k
      induction k generalizing L with
      | zero => intro i; simp
      | succ k' ihk =>
        intro i
        cases L with
        | nil => simp
        | cons x xs =>
          simp only [List.drop_succ_cons, List.getD_cons_succ, Nat.succ_add]
          exact ihk xs i
    have haNew_eq : ∀ t ≤ tlim, aNew.getD t 0 = (rankMultisets g bmax b t aHi).card := by
      intro t ht
      rw [haNew_spec.2 t ht]
      have hb_eq' : b - 1 + 1 = b := by omega
      have hcard := card_rankMultisets_succ (g := g) (bmax := bmax) (b := b - 1) (aHi := aHi)
        (by omega) t
      rw [hb_eq'] at hcard
      rw [hcard]
      change (if mb = 0 then aOld.getD t 0
          else ∑ j ∈ Finset.range (t / b + 1), (mb + j - 1).choose j * aOld.getD (t - j * b) 0) =
        if mb = 0 then (rankMultisets g bmax (b - 1) t aHi).card
        else ∑ i ∈ Finset.range (t / b + 1),
          (mb + i - 1).choose i * (rankMultisets g bmax (b - 1) (t - i * b) aHi).card
      split_ifs with hmb0
      · exact haOld_eq t ht
      · apply Finset.sum_congr rfl
        intro i hi
        have hle : t - i * b ≤ tlim := by omega
        rw [haOld_eq (t - i * b) hle]
    -- Compute histAdd' length & entries
    set histAdd' :=
      if mb == 0 then histAdd
      else
        let diff := (zipSub aNew aOld).drop b
        let contrib := match diff with
          | [] => []
          | d0 :: ds => (d0 - mb) :: ds
        addScaledShift 1 (2 * b + 2 * g) histAdd contrib
    have hh'_len : histAdd'.length = Jmax + 1 := by
      dsimp only [histAdd']
      split_ifs
      · exact hh_len
      · dsimp only [addScaledShift]; rw [addScaledShiftGo_length, hh_len]
    have hh'_getD : ∀ j ≤ Jmax, histAdd'.getD j 0 = histAdd.getD j 0 +
        if 2 * b + 2 * g ≤ j ∧ j - 2 * g - b ≤ tlim then
          maxWeightCount g bmax b (j - 2 * g - b) aHi
        else 0 := by
      intro j hj
      dsimp only [histAdd']
      by_cases hmb0 : mb = 0
      · simp only [beq_iff_eq.mpr hmb0, ↓reduceIte]
        suffices (if 2 * b + 2 * g ≤ j ∧ j - 2 * g - b ≤ tlim then
            maxWeightCount g bmax b (j - 2 * g - b) aHi else 0) = 0 by omega
        split_ifs with hc
        · unfold maxWeightCount
          have hb_eq' : b - 1 + 1 = b := by omega
          have hcard := card_rankMultisets_succ (g := g) (bmax := bmax) (b := b - 1) (aHi := aHi)
            (by omega) (j - 2 * g - b)
          rw [hb_eq'] at hcard
          change (rankMultisets g bmax b (j - 2 * g - b) aHi).card =
            if mb = 0 then (rankMultisets g bmax (b - 1) (j - 2 * g - b) aHi).card
            else _ at hcard
          simp only [hmb0, ↓reduceIte] at hcard
          rw [hcard]; simp
        · rfl
      · simp only [beq_false_of_ne hmb0, Bool.false_eq_true, ↓reduceIte]
        dsimp only [addScaledShift]
        rw [addScaledShiftGo_getD 1 (2 * b + 2 * g) j histAdd _ (by omega)]
        congr 1
        by_cases hlo : 2 * b + 2 * g ≤ j
        · have hhi : j - 2 * g - b ≤ tlim := by dsimp only [tlim]; omega
          simp only [hlo, hhi, and_self, ↓reduceIte, one_mul]
          set diff := (zipSub aNew aOld).drop b
          have hzip_len : (zipSub aNew aOld).length = tlim + 1 := by
            rw [zipSub_length aNew aOld (by omega), haNew_len]
          have hb_le_tlim : b ≤ tlim := by dsimp only [tlim, bmax] at *; omega
          have hdiff_ne : diff ≠ [] := by
            dsimp only [diff]; intro h; have := congrArg List.length h; simp [hzip_len] at this; omega
          have hidx_eq : j - (2 * b + 2 * g) = (j - 2 * g - b) - b := by omega
          rw [hidx_eq]
          set t := j - 2 * g - b
          have ht_ge : b ≤ t := by omega
          have ht_le : t ≤ tlim := hhi
          have hcontrib_getD : (match diff with | [] => [] | d0 :: ds => (d0 - mb) :: ds).getD (t - b) 0 =
              (zipSub aNew aOld).getD t 0 - (if t = b then mb else 0) := by
            cases hdiff : diff with
            | nil => exact absurd hdiff hdiff_ne
            | cons d0 ds =>
              have hd0 : d0 = (zipSub aNew aOld).getD b 0 := by
                have h0 := congrArg (fun L => L.getD 0 0) hdiff.symm
                simp only [diff, List.getD_cons_zero] at h0
                rw [h0, hdrop_getD, Nat.add_zero]
              by_cases htb : t = b
              · rw [htb, Nat.sub_self]; simp [hd0]
              · have htb_pos : 0 < t - b := by omega
                have hget : ((d0 - mb) :: ds).getD (t - b) 0 = diff.getD (t - b) 0 := by
                  rw [hdiff]
                  cases htb' : t - b with
                  | zero => omega
                  | succ k => simp
                rw [hget]
                simp only [htb, ↓reduceIte, Nat.sub_zero]
                dsimp only [diff]
                rw [hdrop_getD, show b + (t - b) = t by omega]
          rw [hcontrib_getD, zipSub_getD aNew aOld t (by omega) (by omega),
            haNew_eq t ht_le, haOld_eq t ht_le]
          unfold maxWeightCount
          have hb0 : ¬ (b = 0 ∨ t < b) := by omega
          simp only [hb0, ↓reduceIte]
          split_ifs <;> rfl
        · simp only [hlo, false_and, ↓reduceIte]
    have hrec := ih (b + 1) aNew histAdd' (by omega) (by omega)
      (by simpa [tlim] using haNew_len) (by simpa [tlim] using haNew_eq) hh'_len
    simp only [Nat.add_sub_cancel] at hrec
    refine ⟨hrec.1, fun j hj => ?_⟩
    rw [hrec.2 j hj, hh'_getD j hj]
    have hIco : Finset.Ico b (bmax + 1) = insert b (Finset.Ico (b + 1) (bmax + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    dsimp only [tlim]
    omega

private lemma two_pow_succ_lt_three_pow {g : ℕ} (hg2 : 2 ≤ g) : 2 ^ (g + 1) < 3 ^ g := by
  induction g with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have h := ih (by omega)
      rw [pow_succ, pow_succ]
      omega

private lemma list_sum_map_eq_sum_count {U : ℕ} (w : ℕ → ℕ) :
    ∀ (L : List ℕ), (∀ x ∈ L, x < U) →
      (L.map w).sum = ∑ r : Fin U, L.count r.val * w r.val := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a as ih =>
    intro hlt
    have ha : a < U := hlt a (by simp)
    have has : ∀ x ∈ as, x < U := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.sum_cons, ih has]
    have hsplit : ∑ r : Fin U, (a :: as).count r.val * w r.val =
        ∑ r : Fin U, (as.count r.val * w r.val + if r.val = a then w r.val else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [List.count_cons]
      by_cases h : r.val = a
      · simp only [h, beq_self_eq_true, ↓reduceIte]; ring
      · have hne : (a == r.val) = false := beq_false_of_ne (Ne.symm h)
        simp only [h, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [hsplit, Finset.sum_add_distrib]
    have hsingle : ∑ r : Fin U, (if r.val = a then w r.val else 0) = w a := by
      rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin U)]
      · simp
      · intro r _ hne
        have : r.val ≠ a := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, Nat.add_comm]

private lemma card_suppLe (g bmax b t : ℕ) (aHi : List ℕ) (hb : b ≤ bmax) :
    ((rankMultisets g bmax bmax t aHi).filter
      (fun c => ∀ r : Fin (UVal g aHi bmax), UVal g aHi b ≤ r.val → (c r).val = 0)).card =
    (rankMultisets g bmax b t aHi).card := by
  have hU_le : UVal g aHi b ≤ UVal g aHi bmax := UVal_mono g aHi hb
  apply Finset.card_bij
    (fun c _ => fun r : Fin (UVal g aHi b) => c ⟨r.val, lt_of_lt_of_le r.isLt hU_le⟩)
  · intro c hc
    simp only [Finset.mem_filter, rankMultisets, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨hsum, hzero⟩
    let hcast : Fin (UVal g aHi bmax) ≃ Fin (UVal g aHi b + (UVal g aHi bmax - UVal g aHi b)) :=
      finCongr (Nat.add_sub_of_le hU_le).symm
    have hsplit : ∑ r : Fin (UVal g aHi bmax), (c r).val * rankWeight g aHi bmax (r.val + 1) =
        ∑ r : Fin (UVal g aHi b), (c ⟨r.val, lt_of_lt_of_le r.isLt hU_le⟩).val *
          rankWeight g aHi bmax (r.val + 1) := by
      rw [← Equiv.sum_comp hcast.symm, Fin.sum_univ_add]
      have htail : ∑ j : Fin (UVal g aHi bmax - UVal g aHi b),
          (c (hcast.symm (Fin.natAdd (UVal g aHi b) j))).val *
            rankWeight g aHi bmax ((hcast.symm (Fin.natAdd (UVal g aHi b) j)).val + 1) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj : UVal g aHi b ≤ (hcast.symm (Fin.natAdd (UVal g aHi b) j)).val := by
          simp [hcast]
        rw [hzero _ hj, zero_mul]
      rw [htail, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro r _
      have hfin : hcast.symm (Fin.castAdd (UVal g aHi bmax - UVal g aHi b) r) =
          ⟨r.val, lt_of_lt_of_le r.isLt hU_le⟩ := Fin.ext (by simp [hcast])
      rw [hfin]
    rw [← hsplit, hsum]
  · intro c₁ hc₁ c₂ hc₂ heq
    have hz₁ := (Finset.mem_filter.mp hc₁).2
    have hz₂ := (Finset.mem_filter.mp hc₂).2
    funext r
    by_cases hr : r.val < UVal g aHi b
    · exact congrFun heq ⟨r.val, hr⟩
    · exact Fin.ext ((hz₁ r (by omega)).trans (hz₂ r (by omega)).symm)
  · intro f hf
    simp only [rankMultisets, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let c : Fin (UVal g aHi bmax) → Fin (t + 1) := fun r =>
      if h : r.val < UVal g aHi b then f ⟨r.val, h⟩ else ⟨0, Nat.succ_pos t⟩
    refine ⟨c, ?_, ?_⟩
    · simp only [Finset.mem_filter, rankMultisets, Finset.mem_univ, true_and]
      refine ⟨?_, fun r hr => by simp [c, show ¬ r.val < UVal g aHi b by omega]⟩
      let hcast : Fin (UVal g aHi bmax) ≃ Fin (UVal g aHi b + (UVal g aHi bmax - UVal g aHi b)) :=
        finCongr (Nat.add_sub_of_le hU_le).symm
      rw [← Equiv.sum_comp hcast.symm, Fin.sum_univ_add]
      have hhead : ∑ r : Fin (UVal g aHi b),
          (c (hcast.symm (Fin.castAdd _ r))).val *
            rankWeight g aHi bmax ((hcast.symm (Fin.castAdd _ r)).val + 1) = t := by
        have h1 : ∑ r : Fin (UVal g aHi b),
            (c (hcast.symm (Fin.castAdd _ r))).val *
              rankWeight g aHi bmax ((hcast.symm (Fin.castAdd _ r)).val + 1) =
            ∑ r : Fin (UVal g aHi b), (f r).val * rankWeight g aHi bmax (r.val + 1) := by
          apply Finset.sum_congr rfl
          intro r _
          simp [c, hcast, r.isLt]
        rw [h1, hf]
      have htail : ∑ j : Fin (UVal g aHi bmax - UVal g aHi b),
          (c (hcast.symm (Fin.natAdd _ j))).val *
            rankWeight g aHi bmax ((hcast.symm (Fin.natAdd _ j)).val + 1) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj : ¬ (hcast.symm (Fin.natAdd (UVal g aHi b) j)).val < UVal g aHi b := by
          have : (hcast.symm (Fin.natAdd (UVal g aHi b) j)).val = UVal g aHi b + j.val := by
            simp [hcast]
          omega
        simp [c, hj]
      rw [hhead, htail, Nat.add_zero]
    · funext r; simp [c, r.isLt]

private lemma count_map_iota_sub_one {L : List ℕ} (hL : ∀ q ∈ L, q.Prime ∧ 3 ≤ q)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (L.map (fun q => iota q - 1)).count (iota p - 1) = L.count p := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    have hq := hL q (by simp)
    have hqs : ∀ r ∈ qs, r.Prime ∧ 3 ≤ r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, List.count_cons, ih hqs]
    have hiff : (iota q - 1 == iota p - 1) = (q == p) := by
      have hiq := iota_pos_of_odd_prime hq.1 hq.2
      have hip := iota_pos_of_odd_prime hp hp3
      by_cases hqp : q = p
      · subst hqp; simp
      · have hne : iota q - 1 ≠ iota p - 1 := by
          intro heq
          exact hqp (iota_inj_on_primes hq.1 hp (by omega))
        rw [beq_false_of_ne hne, beq_false_of_ne hqp]
    rw [hiff]

private lemma rankWeight_mono {g bmax r₁ r₂ : ℕ} {aHi : List ℕ}
    (hr1 : 1 ≤ r₁) (hle : r₁ ≤ r₂) (hrU : r₂ ≤ UVal g aHi bmax) :
    rankWeight g aHi bmax r₁ ≤ rankWeight g aHi bmax r₂ := by
  have h2 := rankWeight_spec (by omega) hrU
  exact (rankWeight_le_iff hr1 (le_trans hle hrU) h2.2.1).mpr (le_trans hle h2.2.2.1)

/-- Soundness of `computeHist` (Lemma 7.3). Assume `2 ≤ g`, `checkPow2Table g aLo aHi = true`,
`2 * g ≤ Jmax`, `J ≤ Jmax` and `pow2Hi g aHi (g + b + 1) - 1 < 2^64` for every
`b ≤ (Jmax - 2 * g) / 2`. For positive rational `R` with `R^g ≤ 2^J`, every finite set
`s` of `IsHeavyQ R` lists satisfies `s.card ≤ (computeHist g Jmax aHi).getD J 0`. -/
theorem card_heavy_le_computeHist {g Jmax J : ℕ} {aLo aHi : List ℕ}
    (hg2 : 2 ≤ g)
    (htab : checkPow2Table g aLo aHi = true)
    (hJ : 2 * g ≤ Jmax) (hJ_le : J ≤ Jmax)
    (h64 : ∀ b ≤ (Jmax - 2 * g) / 2, pow2Hi g aHi (g + b + 1) - 1 < 2 ^ 64)
    {R : ℚ} (_hR_pos : 0 < R) (hRJ : R ^ g ≤ (2 : ℚ) ^ J)
    (s : Finset (List ℕ)) (hs : ∀ Q ∈ s, IsHeavyQ R Q) :
    s.card ≤ (computeHist g Jmax aHi).getD J 0 := by
  set bmax := (Jmax - 2 * g) / 2
  set Umax := UVal g aHi bmax
  -- Express `(computeHist g Jmax aHi).getD J 0` as the exact double sum of `maxWeightCount`
  have hhist_eq : (computeHist g Jmax aHi).getD J 0 =
      ∑ j ∈ Finset.range (J + 1),
        ∑ b ∈ Finset.Ico 1 (bmax + 1),
          if 2 * b + 2 * g ≤ j then maxWeightCount g bmax b (j - 2 * g - b) aHi else 0 := by
    unfold computeHist
    set a0 := 1 :: List.replicate (Jmax - 2 * g) 0
    set h0 := List.replicate (Jmax + 1) 0
    have ha0_len : a0.length = Jmax - 2 * g - (1 - 1) + 1 := by simp [a0]
    have ha0_eq : ∀ t ≤ Jmax - 2 * g - (1 - 1),
        a0.getD t 0 = (rankMultisets g bmax (1 - 1) t aHi).card := by
      intro t ht
      rw [Nat.sub_self, card_rankMultisets_zero]
      cases t with
      | zero => simp [a0]
      | succ t' =>
        simp only [a0, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        rw [getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    have hh0_len : h0.length = Jmax + 1 := by simp [h0]
    have hdp := dpLoop_spec (g := g) (Jmax := Jmax) (aHi := aHi) hJ bmax 1 a0 h0
      le_rfl (by omega) ha0_len ha0_eq hh0_len
    simp only [Nat.sub_self, UVal] at hdp
    dsimp only [bmax] at hdp
    unfold prefixSums
    rw [prefixSumsGo_getD _ 0 J (by rw [hdp.1]; omega), Nat.zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ Jmax := by have := Finset.mem_range.mp hj; omega
    rw [hdp.2 j hj_le]
    have hh0_zero : h0.getD j 0 = 0 := by
      dsimp only [h0]
      rw [getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    rw [hh0_zero, Nat.zero_add]
    apply Finset.sum_congr rfl
    intro b _
    have hiff : (2 * b + 2 * g ≤ j ∧ j - 2 * g - b ≤ Jmax - 2 * g - b) ↔ 2 * b + 2 * g ≤ j := by
      constructor
      · exact fun h => h.1
      · intro h; exact ⟨h, by omega⟩
    simp only [hiff]
    rfl
  -- Dominance: for any odd prime p with p^g < 2^(g + b + 1) and b ≤ bmax, rankWeight (iota p) ≤ b
  have hdom : ∀ p b : ℕ, p.Prime → 3 ≤ p → b ≤ bmax →
      (p : ℚ) ^ g < (2 : ℚ) ^ (g + b + 1) →
      1 ≤ iota p ∧ iota p ≤ Umax ∧ rankWeight g aHi bmax (iota p) ≤ b := by
    intro p b hp hp3 hb hpg
    have hhi_pow := pow2_le_pow2Hi_pow htab (g + b + 1)
    have hp_lt_hi : p < pow2Hi g aHi (g + b + 1) := by
      by_contra hge
      have hle : (pow2Hi g aHi (g + b + 1) : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (by omega : pow2Hi g aHi (g + b + 1) ≤ p)
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hle g
      linarith
    have hp_le_ub : p ≤ pow2Hi g aHi (g + b + 1) - 1 := by omega
    have hiota_pos : 1 ≤ iota p := iota_pos_of_odd_prime hp hp3
    have hpi_le : Nat.primeCounting p ≤ piPlus (pow2Hi g aHi (g + b + 1) - 1) :=
      le_trans (Nat.monotone_primeCounting hp_le_ub) (primeCounting_le_piPlus (h64 b hb))
    have hiota_le_Ub : iota p ≤ UVal g aHi b := by
      cases b with
      | zero =>
        exfalso
        have h3 : 2 ^ (g + 1) < 3 ^ g := two_pow_succ_lt_three_pow hg2
        have h3p : 3 ^ g ≤ p ^ g := Nat.pow_le_pow_left hp3 g
        have hlt_q : (2 : ℚ) ^ (g + 1) < (p : ℚ) ^ g := by exact_mod_cast lt_of_lt_of_le h3 h3p
        rw [Nat.add_zero] at hpg
        linarith
      | succ b' =>
        unfold UVal
        rw [natMax_eq_max]
        have harg : g + b' + 2 = g + (b' + 1) + 1 := by omega
        rw [harg]
        have : iota p ≤ piPlus (pow2Hi g aHi (g + (b' + 1) + 1) - 1) - 1 := by unfold iota; omega
        exact le_trans this (le_max_right _ _)
    have hiota_le_Umax : iota p ≤ Umax := le_trans hiota_le_Ub (UVal_mono g aHi hb)
    exact ⟨hiota_pos, hiota_le_Umax, (rankWeight_le_iff hiota_pos hiota_le_Umax hb).mpr hiota_le_Ub⟩
  -- For every odd prime p, define its log-scale bucket `kOf p := Nat.log 2 (p^g) - g`
  let kOf : ℕ → ℕ := fun p => Nat.log 2 (p ^ g) - g
  have hkOf_props : ∀ p : ℕ, 3 ≤ p →
      1 ≤ kOf p ∧ (2 : ℚ) ^ kOf p ≤ ((p : ℚ) / 2) ^ g ∧ (p : ℚ) ^ g < (2 : ℚ) ^ (g + kOf p + 1) := by
    intro p hp3
    have h3 : 2 ^ (g + 1) < 3 ^ g := two_pow_succ_lt_three_pow hg2
    have h3p : 2 ^ (g + 1) ≤ p ^ g := le_of_lt (lt_of_lt_of_le h3 (Nat.pow_le_pow_left hp3 g))
    have hlog_ge : g + 1 ≤ Nat.log 2 (p ^ g) := Nat.le_log_of_pow_le (by decide) h3p
    have hk1 : 1 ≤ kOf p := by dsimp only [kOf]; omega
    have hgk : g + kOf p = Nat.log 2 (p ^ g) := by dsimp only [kOf]; omega
    have hlo_n : 2 ^ (g + kOf p) ≤ p ^ g := by
      rw [hgk]; exact Nat.pow_log_le_self 2 (by positivity)
    have hhi_n : p ^ g < 2 ^ (g + kOf p + 1) := by
      rw [hgk]; exact Nat.lt_pow_succ_log_self (by decide) (p ^ g)
    refine ⟨hk1, ?_, by exact_mod_cast hhi_n⟩
    rw [div_pow, le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ g), ← pow_add, Nat.add_comm]
    exact_mod_cast hlo_n
  have hlistW_pow : ∀ L : List ℕ, IsOddPrimeList L →
      (2 : ℚ) ^ (L.map kOf).sum ≤ (listW L) ^ g := by
    intro L
    induction L with
    | nil => intro _; simp [listW]
    | cons p ps ih =>
      intro hL
      have hp3 : 3 ≤ p := (hL.2 p (by simp)).2
      have hps : IsOddPrimeList ps :=
        ⟨(List.pairwise_cons.mp hL.1).2, fun q hq => hL.2 q (List.mem_cons_of_mem _ hq)⟩
      have h1 := (hkOf_props p hp3).2.1
      have h2 := ih hps
      have hw : listW (p :: ps) = ((p : ℚ) / 2) * listW ps := by
        unfold listW; simp only [List.prod_cons, List.length_cons, pow_succ', Nat.cast_mul]; ring
      rw [List.map_cons, List.sum_cons, pow_add, hw, mul_pow]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  -- Define `wOf`, `bOf`, `tOf`, `jOf` for every heavy list `Q ∈ s`
  let wOf : ℕ → ℕ := fun p => rankWeight g aHi bmax (iota p)
  let bOf : List ℕ → ℕ := fun Q => wOf (listMax Q)
  let tOf : List ℕ → ℕ := fun Q => (Q.map wOf).sum
  let jOf : List ℕ → ℕ := fun Q => 2 * g + tOf Q + bOf Q
  have hQ_props : ∀ Q ∈ s,
      (∀ p ∈ Q, 1 ≤ iota p ∧ iota p ≤ Umax ∧ 1 ≤ wOf p ∧ wOf p ≤ bOf Q) ∧
      1 ≤ bOf Q ∧ bOf Q ≤ bmax ∧ bOf Q < tOf Q ∧ jOf Q ≤ J := by
    intro Q hQ
    rcases hs Q hQ with ⟨hodd, hlen2, hVle⟩
    have hne : Q ≠ [] := by intro h; simp [h] at hlen2
    set P := listMax Q
    have hP_mem : P ∈ Q := listMax_mem hne
    have hP_odd := hodd.2 P hP_mem
    have hP_k := hkOf_props P hP_odd.2
    -- `2^(2g + sum kOf + kOf P) ≤ (listV Q * P^2)^g ≤ R^g ≤ 2^J`
    have hVP2 : listV Q * (P : ℚ) ^ 2 = 4 * listW Q * ((P : ℚ) / 2) := by
      have hw := listW_eq_listV_mul_half_max hne
      rw [hw]; ring
    have hpow_le : (2 : ℚ) ^ (2 * g + (Q.map kOf).sum + kOf P) ≤ (2 : ℚ) ^ J := by
      calc (2 : ℚ) ^ (2 * g + (Q.map kOf).sum + kOf P)
          = (4 : ℚ) ^ g * (2 : ℚ) ^ (Q.map kOf).sum * (2 : ℚ) ^ kOf P := by
            rw [pow_add, pow_add, show (4 : ℚ) ^ g = (2 : ℚ) ^ (2 * g) by
              rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]]
        _ ≤ (4 : ℚ) ^ g * (listW Q) ^ g * ((P : ℚ) / 2) ^ g := by
            have h1 := hlistW_pow Q hodd
            have h2 := hP_k.2.1
            have h3 : (4 : ℚ) ^ g * (2 : ℚ) ^ (Q.map kOf).sum ≤ (4 : ℚ) ^ g * (listW Q) ^ g :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            have hwQ_nn : (0 : ℚ) ≤ (listW Q) ^ g :=
              pow_nonneg (le_of_lt (listW_pos Q (fun p hp => (hodd.2 p hp).1.pos))) g
            exact mul_le_mul h3 h2 (by positivity) (mul_nonneg (by positivity) hwQ_nn)
        _ = (listV Q * (P : ℚ) ^ 2) ^ g := by rw [hVP2, mul_pow, mul_pow]
        _ ≤ R ^ g := pow_le_pow_left₀ (by have := listV_pos hodd; positivity) hVle g
        _ ≤ (2 : ℚ) ^ J := hRJ
    have hexp_le : 2 * g + (Q.map kOf).sum + kOf P ≤ J := by
      by_contra hgt
      have h1 : (2 : ℚ) ^ J < (2 : ℚ) ^ (2 * g + (Q.map kOf).sum + kOf P) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by omega)
      linarith
    have hsum_k_ge : kOf P + 1 ≤ (Q.map kOf).sum := by
      have hdecomp := List.dropLast_append_getLast hne
      have hdl_ne : Q.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_dropLast] at this; simp at this; omega
      obtain ⟨q₀, qs, hdl_eq⟩ := List.exists_cons_of_ne_nil hdl_ne
      have hq₀_mem : q₀ ∈ Q := by
        rw [← hdecomp, hdl_eq]; simp
      have hq₀_k : 1 ≤ kOf q₀ := (hkOf_props q₀ (hodd.2 q₀ hq₀_mem).2).1
      have hP_eq : P = listMax Q := rfl
      conv_rhs => rw [← hdecomp, List.map_append, List.sum_append, hdl_eq]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        ← listMax_eq_getLast hne, ← hP_eq]
      omega
    have hkP_le_bmax : kOf P ≤ bmax := by dsimp only [bmax]; omega
    have hp_all : ∀ p ∈ Q, 1 ≤ iota p ∧ iota p ≤ Umax ∧ 1 ≤ wOf p ∧ wOf p ≤ kOf p := by
      intro p hp
      have hp_odd := hodd.2 p hp
      have hp_le_P : p ≤ P := le_listMax_of_mem hodd.1 hp
      have hkp_le_kP : kOf p ≤ kOf P := by
        dsimp only [kOf]
        exact Nat.sub_le_sub_right (Nat.log_mono_right (Nat.pow_le_pow_left hp_le_P g)) g
      have hkp_bmax : kOf p ≤ bmax := le_trans hkp_le_kP hkP_le_bmax
      have hd := hdom p (kOf p) hp_odd.1 hp_odd.2 hkp_bmax (hkOf_props p hp_odd.2).2.2
      have hw1 : 1 ≤ wOf p := (rankWeight_spec hd.1 hd.2.1).1
      exact ⟨hd.1, hd.2.1, hw1, hd.2.2⟩
    have hP_all := hp_all P hP_mem
    have hb_ge1 : 1 ≤ bOf Q := hP_all.2.2.1
    have hb_le : bOf Q ≤ bmax := le_trans hP_all.2.2.2 hkP_le_bmax
    have hp_le_b : ∀ p ∈ Q, 1 ≤ iota p ∧ iota p ≤ Umax ∧ 1 ≤ wOf p ∧ wOf p ≤ bOf Q := by
      intro p hp
      have hpa := hp_all p hp
      have hp_le_P : p ≤ P := le_listMax_of_mem hodd.1 hp
      have hmono : wOf p ≤ wOf P :=
        rankWeight_mono hpa.1 (iota_mono hp_le_P) hP_all.2.1
      exact ⟨hpa.1, hpa.2.1, hpa.2.2.1, hmono⟩
    have ht_le_k : tOf Q ≤ (Q.map kOf).sum := by
      dsimp only [tOf]
      have hgen : ∀ L : List ℕ, (∀ p ∈ L, wOf p ≤ kOf p) → (L.map wOf).sum ≤ (L.map kOf).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hle
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hle x (by simp)) (ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)))
      exact hgen Q (fun p hp => (hp_all p hp).2.2.2)
    have ht_gt_b : bOf Q < tOf Q := by
      have hdecomp := List.dropLast_append_getLast hne
      have hdl_ne : Q.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_dropLast] at this; simp at this; omega
      obtain ⟨q₀, qs, hdl_eq⟩ := List.exists_cons_of_ne_nil hdl_ne
      have hq₀_mem : q₀ ∈ Q := by rw [← hdecomp, hdl_eq]; simp
      have hq₀_w : 1 ≤ wOf q₀ := (hp_all q₀ hq₀_mem).2.2.1
      dsimp only [tOf, bOf]
      conv_rhs => rw [← hdecomp, List.map_append, List.sum_append, hdl_eq]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
        ← listMax_eq_getLast hne]
      omega
    refine ⟨hp_le_b, hb_ge1, hb_le, ht_gt_b, ?_⟩
    have hb_le_kP : bOf Q ≤ kOf P := hP_all.2.2.2
    dsimp only [jOf]
    omega
  -- Partition `s` by `(jOf Q, bOf Q)` into `Finset.range (J + 1) ×ˢ Finset.Ico 1 (bmax + 1)`
  rw [hhist_eq]
  have hpart : s.card = ∑ j ∈ Finset.range (J + 1), ∑ b ∈ Finset.Ico 1 (bmax + 1),
      (s.filter (fun Q => jOf Q = j ∧ bOf Q = b)).card := by
    rw [← Finset.sum_product']
    rw [← Finset.card_biUnion]
    · congr 1; ext Q
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_Ico,
        Finset.mem_filter]
      constructor
      · intro hQ
        have hp := hQ_props Q hQ
        exact ⟨(jOf Q, bOf Q), ⟨by omega, by omega, by omega⟩, hQ, rfl, rfl⟩
      · rintro ⟨_, _, hQ, _, _⟩; exact hQ
    · intro x _ y _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Q h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2))
  rw [hpart]
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro b hb
  set sf := s.filter (fun Q => jOf Q = j ∧ bOf Q = b)
  by_cases hsf : sf.Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hsf
    have hQ₀_s := (Finset.mem_filter.mp hQ₀).1
    have hQ₀_eq := (Finset.mem_filter.mp hQ₀).2
    have hQ₀_p := hQ_props Q₀ hQ₀_s
    have hb_ge1 : 1 ≤ b := by omega
    have hb_le : b ≤ bmax := by omega
    have h2bg : 2 * b + 2 * g ≤ j := by
      have : jOf Q₀ = 2 * g + tOf Q₀ + bOf Q₀ := rfl
      omega
    simp only [h2bg, ↓reduceIte]
    set t := j - 2 * g - b
    have ht_gt_b : b < t := by
      have : jOf Q₀ = 2 * g + tOf Q₀ + bOf Q₀ := rfl
      omega
    -- Unfold `maxWeightCount` at `1 ≤ b`, `b < t`
    have hmwc : maxWeightCount g bmax b t aHi =
        ((rankMultisets g bmax bmax t aHi).filter
          (fun c => ∀ r : Fin Umax, UVal g aHi b ≤ r.val → (c r).val = 0) \
         (rankMultisets g bmax bmax t aHi).filter
          (fun c => ∀ r : Fin Umax, UVal g aHi (b - 1) ≤ r.val → (c r).val = 0)).card := by
      unfold maxWeightCount
      have hc1 : ¬ (b = 0 ∨ t < b) := by omega
      have hc2 : t ≠ b := by omega
      simp only [hc1, hc2, ↓reduceIte]
      have hsub : (rankMultisets g bmax bmax t aHi).filter
            (fun c => ∀ r : Fin Umax, UVal g aHi (b - 1) ≤ r.val → (c r).val = 0) ⊆
          (rankMultisets g bmax bmax t aHi).filter
            (fun c => ∀ r : Fin Umax, UVal g aHi b ≤ r.val → (c r).val = 0) := by
        intro c hc
        simp only [Finset.mem_filter] at hc ⊢
        refine ⟨hc.1, fun r hr => hc.2 r (le_trans (UVal_mono g aHi (by omega)) hr)⟩
      rw [Finset.card_sdiff_of_subset hsub, card_suppLe g bmax b t aHi hb_le,
        card_suppLe g bmax (b - 1) t aHi (by omega)]
    rw [hmwc]
    -- Inject `sf` into `suppLe b t \ suppLe (b - 1) t` via `Q ↦ multiplicity vector c_Q`
    let f : List ℕ → (Fin Umax → Fin (t + 1)) := fun Q r =>
      let cnt := (Q.map (fun p => iota p - 1)).count r.val
      if h : cnt < t + 1 then ⟨cnt, h⟩ else ⟨0, Nat.succ_pos t⟩
    have hf_val : ∀ Q ∈ sf, ∀ r : Fin Umax, (f Q r).val = (Q.map (fun p => iota p - 1)).count r.val := by
      intro Q hQ r
      have hQs := (Finset.mem_filter.mp hQ).1
      have hQeq := (Finset.mem_filter.mp hQ).2
      have hQp := hQ_props Q hQs
      have htQ : tOf Q = t := by
        have : jOf Q = 2 * g + tOf Q + bOf Q := rfl
        omega
      have hcnt_le_len : (Q.map (fun p => iota p - 1)).count r.val ≤ Q.length := by
        calc (Q.map (fun p => iota p - 1)).count r.val ≤ (Q.map (fun p => iota p - 1)).length :=
              List.count_le_length
          _ = Q.length := List.length_map _
      have hlen_le_t : Q.length ≤ tOf Q := by
        dsimp only [tOf]
        have hgen : ∀ L : List ℕ, (∀ p ∈ L, 1 ≤ wOf p) → L.length ≤ (L.map wOf).sum := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons x xs ih =>
            intro h1
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := h1 x (by simp)
            have := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
            omega
        exact hgen Q (fun p hp => (hQp.1 p hp).2.2.1)
      have hlt : (Q.map (fun p => iota p - 1)).count r.val < t + 1 := by omega
      simp only [f, hlt, ↓reduceDIte]
    apply Finset.card_le_card_of_injOn f
    · intro Q hQ
      have hQs := (Finset.mem_filter.mp hQ).1
      have hQeq := (Finset.mem_filter.mp hQ).2
      have hQp := hQ_props Q hQs
      have htQ : tOf Q = t := by
        have : jOf Q = 2 * g + tOf Q + bOf Q := rfl
        omega
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, rankMultisets, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- Sum of weights equals `t`
        have hsum_eq : ∑ r : Fin Umax, (f Q r).val * rankWeight g aHi bmax (r.val + 1) =
            ∑ r : Fin Umax, (Q.map (fun p => iota p - 1)).count r.val *
              rankWeight g aHi bmax (r.val + 1) :=
          Finset.sum_congr rfl (fun r _ => by rw [hf_val Q hQ r])
        rw [hsum_eq, ← list_sum_map_eq_sum_count (fun x => rankWeight g aHi bmax (x + 1))
            (Q.map (fun p => iota p - 1)) (by
              intro x hx
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              have := hQp.1 p hp; omega)]
        rw [List.map_map]
        have hcomp : Q.map ((fun x => rankWeight g aHi bmax (x + 1)) ∘ (fun p => iota p - 1)) =
            Q.map wOf := by
          apply List.map_congr_left
          intro p hp
          have h1 := (hQp.1 p hp).1
          simp only [Function.comp_apply, wOf, Nat.sub_add_cancel h1]
        rw [hcomp]
        exact htQ
      · -- Supported below `UVal g aHi b`
        intro r hr
        rw [hf_val Q hQ r]
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, heq⟩
        have hpa := hQp.1 p hp
        have hle_b : rankWeight g aHi bmax (iota p) ≤ b := by
          rw [← hQeq.2]; exact hpa.2.2.2
        have hiota_le : iota p ≤ UVal g aHi b :=
          (rankWeight_le_iff hpa.1 hpa.2.1 hb_le).mp hle_b
        omega
      · -- NOT supported below `UVal g aHi (b - 1)`
        intro hbad
        have hne : Q ≠ [] := by intro h; have := (hs Q hQs).2.1; simp [h] at this
        set P := listMax Q
        have hP_mem : P ∈ Q := listMax_mem hne
        have hPa := hQp.1 P hP_mem
        have hwP : rankWeight g aHi bmax (iota P) = b := hQeq.2
        have hgt_U : UVal g aHi (b - 1) < iota P := by
          have hsp := (rankWeight_spec hPa.1 hPa.2.1).2.2.2 (b - 1) (by omega)
          exact hsp
        let r₀ : Fin Umax := ⟨iota P - 1, by omega⟩
        have hz := hbad.2 r₀ (by dsimp only [r₀]; omega)
        rw [hf_val Q hQ r₀] at hz
        have hmem : r₀.val ∈ Q.map (fun p => iota p - 1) :=
          List.mem_map.mpr ⟨P, hP_mem, rfl⟩
        have hpos : 0 < (Q.map (fun p => iota p - 1)).count r₀.val := List.count_pos_iff.mpr hmem
        omega
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      have hQ₁s := (Finset.mem_filter.mp hQ₁).1
      have hQ₂s := (Finset.mem_filter.mp hQ₂).1
      have hQ₁p := hQ_props Q₁ hQ₁s
      have hQ₂p := hQ_props Q₂ hQ₂s
      have hodd₁ := (hs Q₁ hQ₁s).1
      have hodd₂ := (hs Q₂ hQ₂s).1
      have hperm : Q₁.Perm Q₂ := by
        rw [List.perm_iff_count]
        intro p
        by_cases hp : p.Prime ∧ 3 ≤ p ∧ iota p ≤ Umax
        · have hi_pos := iota_pos_of_odd_prime hp.1 hp.2.1
          let r : Fin Umax := ⟨iota p - 1, by omega⟩
          have h1 := count_map_iota_sub_one hodd₁.2 hp.1 hp.2.1
          have h2 := count_map_iota_sub_one hodd₂.2 hp.1 hp.2.1
          have hr_eq : (f Q₁ r).val = (f Q₂ r).val := congrArg Fin.val (congrFun heq r)
          rw [hf_val Q₁ hQ₁ r, hf_val Q₂ hQ₂ r] at hr_eq
          dsimp only [r] at hr_eq
          omega
        · have hnot1 : p ∉ Q₁ := fun hm =>
            hp ⟨(hodd₁.2 p hm).1, (hodd₁.2 p hm).2, (hQ₁p.1 p hm).2.1⟩
          have hnot2 : p ∉ Q₂ := fun hm =>
            hp ⟨(hodd₂.2 p hm).1, (hodd₂.2 p hm).2, (hQ₂p.1 p hm).2.1⟩
          rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
      exact eq_of_perm_of_pairwise_le hperm hodd₁.1 hodd₂.1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsf, Finset.card_empty]
    exact Nat.zero_le _

/-! ## Section 4: Light ceiling (Lemma 7.4), `V(Q) < 4` cases, and block checker (Lemma 7.5) -/

/-- Exact kernel-reducible tail sum `∑_{r ≥ 1, 3^{r+1} ≤ 2^r Rhi} (piPlus(pow2Hi e_r) - 1)`
with fail-closed `< 2^64` and fuel termination checks. -/
def lightTailSumGo (g j Rhi : ℕ) (aHi : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, p3, p2, acc => if p2 * Rhi < p3 then some acc else none
  | fuel + 1, r, p3, p2, acc =>
    if p2 * Rhi < p3 then some acc
    else
      let er := (r * g + j + 1 + r) / (r + 1)
      let x := pow2Hi g aHi er
      if x < (1 <<< 64) then
        lightTailSumGo g j Rhi aHi fuel (r + 1) (p3 * 3) (p2 * 2) (acc + (piPlus x - 1))
      else none

def lightTailSum (g j Rhi : ℕ) (aHi : List ℕ) : Option ℕ :=
  lightTailSumGo g j Rhi aHi 100 1 9 2 0

private lemma lightTailSumGo_spec {g j Rhi : ℕ} {aHi : List ℕ} :
    ∀ (fuel r acc res : ℕ),
      lightTailSumGo g j Rhi aHi fuel r (3 ^ (r + 1)) (2 ^ r) acc = some res →
      ∃ rEnd, r ≤ rEnd ∧ 2 ^ rEnd * Rhi < 3 ^ (rEnd + 1) ∧
        (∀ r', r ≤ r' → r' < rEnd → pow2Hi g aHi ((r' * g + j + 1 + r') / (r' + 1)) < 2 ^ 64) ∧
        res = acc + ∑ r' ∈ Finset.Ico r rEnd,
          (piPlus (pow2Hi g aHi ((r' * g + j + 1 + r') / (r' + 1))) - 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r acc res h
    unfold lightTailSumGo at h
    split_ifs at h with hstop
    · injection h with hres
      exact ⟨r, le_rfl, hstop, fun _ h1 h2 => by omega, by simp [hres]⟩
  | succ fuel ih =>
    intro r acc res h
    unfold lightTailSumGo at h
    dsimp only at h
    split_ifs at h with hstop h64
    · injection h with hres
      exact ⟨r, le_rfl, hstop, fun _ h1 h2 => by omega, by simp [hres]⟩
    · have hsh64 : 1 <<< 64 = 2 ^ 64 := by decide
      rw [hsh64] at h64
      have hp3 : 3 ^ (r + 1) * 3 = 3 ^ (r + 1 + 1) := (pow_succ 3 (r + 1)).symm
      have hp2 : 2 ^ r * 2 = 2 ^ (r + 1) := (pow_succ 2 r).symm
      rw [hp3, hp2] at h
      obtain ⟨rEnd, hrle, hlt, h64rec, hsum⟩ := ih (r + 1) _ res h
      refine ⟨rEnd, by omega, hlt, ?_, ?_⟩
      · intro r' h1 h2
        by_cases hrr : r' = r
        · subst hrr; exact h64
        · exact h64rec r' (by omega) h2
      · rw [hsum]
        have hIco : Finset.Ico r rEnd = insert r (Finset.Ico (r + 1) rEnd) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        omega

private lemma list_map_sum_eq_sum_range (f : ℕ → ℕ) :
    ∀ L : List ℕ, (L.map f).sum = ∑ r ∈ Finset.range L.length, f (L.getD r 0) := by
  intro L
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    have h0 : (a :: as).getD 0 0 = a := rfl
    have hs : ∀ i, (a :: as).getD (i + 1) 0 = as.getD i 0 := fun _ => rfl
    simp only [h0, hs]
    omega

/-- Lemma 7.4: light rank-sum ceiling from `lightTailSum` with zero `i`-th roots. -/
lemma listSigma_le_lightTailSum {g j Rhi M tail : ℕ} {aLo aHi : List ℕ}
    (hg : 0 < g) (htab : checkPow2Table g aLo aHi = true)
    {R : ℚ} (_hR_pos : 0 < R) (hR_le : R ≤ (Rhi : ℚ)) (hRj : R ^ g ≤ (2 : ℚ) ^ (j + 1))
    (hM64 : M < 2 ^ 64)
    (htail : lightTailSum g j Rhi aHi = some tail)
    {Q : List ℕ} (hQL : IsLightQ R Q) (hM : listMax Q ≤ M) :
    listSigma Q ≤ (piPlus M - 1) + tail := by
  rcases hQL with ⟨hodd, hlen2, hw_le⟩
  obtain ⟨rEnd, hrEnd1, hrEnd_stop, hr64, htail_eq⟩ :=
    lightTailSumGo_spec (g := g) (j := j) (Rhi := Rhi) (aHi := aHi) 100 1 0 tail htail
  rw [Nat.zero_add] at htail_eq
  set L := Q.reverse
  have hL_len : L.length = Q.length := List.length_reverse
  have hL_pos : 0 < L.length := by omega
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos hL_pos
  have hL_pair : L.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hodd.1
  have hL_odd : ∀ p ∈ L, p.Prime ∧ 3 ≤ p := fun p hp => hodd.2 p (List.mem_reverse.mp hp)
  have hL_w : listW L = listW Q := by
    unfold listW; rw [List.prod_reverse, List.length_reverse]
  have hL0 : L[0]'hL_pos = listMax Q := by
    have hQne : Q ≠ [] := by intro h; simp [h] at hlen2
    rw [listMax_eq_getLast hQne]
    simp [L, List.getElem_reverse, List.getLast_eq_getElem]
  -- Key bound for each index `r < L.length`: `(L[r] / 2)^(r+1) ≤ listW L ≤ R / 2`
  have hLr_bound : ∀ (r : ℕ) (hr : r < L.length),
      ((L[r] : ℚ) / 2) ^ (r + 1) ≤ R / 2 := by
    intro r hr
    have hsplit : L = L.take (r + 1) ++ L.drop (r + 1) := (List.take_append_drop (r + 1) L).symm
    have hw_split : listW L = listW (L.take (r + 1)) * listW (L.drop (r + 1)) := by
      unfold listW
      conv_lhs => rw [hsplit, List.prod_append, List.length_append, pow_add, Nat.cast_mul]
      ring
    have hdrop_ge1 : (1 : ℚ) ≤ listW (L.drop (r + 1)) := by
      have hge2 : ∀ M : List ℕ, (∀ p ∈ M, 2 ≤ p) → (1 : ℚ) ≤ listW M := by
        intro M
        induction M with
        | nil => intro _; simp [listW]
        | cons x xs ih =>
          intro h2
          have hx : (1 : ℚ) ≤ (x : ℚ) / 2 := by
            have : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast h2 x (by simp)
            linarith
          have hxs := ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
          have hw : listW (x :: xs) = ((x : ℚ) / 2) * listW xs := by
            unfold listW; simp only [List.prod_cons, List.length_cons, pow_succ', Nat.cast_mul]; ring
          rw [hw]; nlinarith
      exact hge2 _ (fun p hp => by have := (hL_odd p (List.mem_of_mem_drop hp)).2; omega)
    have htake_ge : ((L[r] : ℚ) / 2) ^ (r + 1) ≤ listW (L.take (r + 1)) := by
      have hlen_t : (L.take (r + 1)).length = r + 1 := by rw [List.length_take]; omega
      have hall_ge : ∀ x ∈ L.take (r + 1), L[r] ≤ x := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.getElem_take]
        have hi_lt : i < L.length := by omega
        by_cases hir : i = r
        · subst hir; exact le_rfl
        · have hir_lt : i < r := by omega
          exact List.pairwise_iff_getElem.mp hL_pair i r hi_lt hr hir_lt
      have hprod_ge : ∀ M : List ℕ, (∀ x ∈ M, L[r] ≤ x) → L[r] ^ M.length ≤ M.prod := by
        intro M
        induction M with
        | nil => intro _; simp
        | cons a as ih =>
          intro hge
          rw [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hge a (by simp)) (ih (fun y hy => hge y (List.mem_cons_of_mem _ hy)))
      unfold listW
      rw [hlen_t, div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (hlen_t ▸ hprod_ge (L.take (r + 1)) hall_ge)
    calc ((L[r] : ℚ) / 2) ^ (r + 1)
        ≤ listW (L.take (r + 1)) * 1 := by linarith
      _ ≤ listW (L.take (r + 1)) * listW (L.drop (r + 1)) :=
          mul_le_mul_of_nonneg_left hdrop_ge1
            (le_of_lt (listW_pos _ (fun p hp => (hL_odd p (List.mem_of_mem_take hp)).1.pos)))
      _ = listW L := hw_split.symm
      _ = listW Q := hL_w
      _ ≤ R / 2 := hw_le
  -- Every `r < L.length` satisfies `r < rEnd`!
  have hlen_le_rEnd : L.length ≤ rEnd := by
    by_contra hgt
    have hrEnd_lt : rEnd < L.length := by omega
    have h1 := hLr_bound rEnd hrEnd_lt
    have h3 : (3 : ℚ) ≤ (L[rEnd] : ℚ) := by
      exact_mod_cast (hL_odd L[rEnd] (List.getElem_mem hrEnd_lt)).2
    have h2 : (3 / 2 : ℚ) ^ (rEnd + 1) ≤ (Rhi : ℚ) / 2 := by
      calc (3 / 2 : ℚ) ^ (rEnd + 1) ≤ ((L[rEnd] : ℚ) / 2) ^ (rEnd + 1) :=
            pow_le_pow_left₀ (by norm_num) (by linarith) _
        _ ≤ R / 2 := h1
        _ ≤ (Rhi : ℚ) / 2 := by linarith
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 2)] at h2
    have hnat : 3 ^ (rEnd + 1) ≤ 2 ^ rEnd * Rhi := by
      have hq : (3 : ℚ) ^ (rEnd + 1) * 2 ≤ (Rhi : ℚ) * ((2 : ℚ) ^ rEnd * 2) := by
        simpa [pow_succ] using h2
      have hq2 : (3 : ℚ) ^ (rEnd + 1) ≤ (2 : ℚ) ^ rEnd * (Rhi : ℚ) := by linarith
      exact_mod_cast hq2
    omega
  -- For each `1 ≤ r < L.length`, bound `L[r] ≤ pow2Hi g aHi er`
  have hLr_le_pow2Hi : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r < L.length),
      L[r] ≤ pow2Hi g aHi ((r * g + j + 1 + r) / (r + 1)) := by
    intro r hr1 hr
    set er := (r * g + j + 1 + r) / (r + 1)
    have her_ge : r * g + j + 1 ≤ (r + 1) * er := by
      have := Nat.lt_div_mul_add (a := r * g + j + 1 + r) (by omega : 0 < r + 1)
      dsimp only [er]
      nlinarith
    have h1 := hLr_bound r hr
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 2)] at h1
    have h2 : (L[r] : ℚ) ^ (r + 1) ≤ (2 : ℚ) ^ r * R := by
      have : (L[r] : ℚ) ^ (r + 1) * 2 ≤ R * ((2 : ℚ) ^ r * 2) := by
        simpa [pow_succ] using h1
      linarith
    have h3 : (L[r] : ℚ) ^ ((r + 1) * g) ≤ (pow2Hi g aHi er : ℚ) ^ ((r + 1) * g) := by
      calc (L[r] : ℚ) ^ ((r + 1) * g)
          = ((L[r] : ℚ) ^ (r + 1)) ^ g := by rw [pow_mul]
        _ ≤ ((2 : ℚ) ^ r * R) ^ g := pow_le_pow_left₀ (by positivity) h2 g
        _ = (2 : ℚ) ^ (r * g) * R ^ g := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 : ℚ) ^ (r * g) * (2 : ℚ) ^ (j + 1) :=
            mul_le_mul_of_nonneg_left hRj (by positivity)
        _ = (2 : ℚ) ^ (r * g + j + 1) := by rw [← pow_add, show r * g + (j + 1) = r * g + j + 1 by omega]
        _ ≤ (2 : ℚ) ^ ((r + 1) * er) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) her_ge
        _ = ((2 : ℚ) ^ er) ^ (r + 1) := by rw [Nat.mul_comm, pow_mul]
        _ ≤ ((pow2Hi g aHi er : ℚ) ^ g) ^ (r + 1) :=
            pow_le_pow_left₀ (by positivity) (pow2_le_pow2Hi_pow htab er) (r + 1)
        _ = (pow2Hi g aHi er : ℚ) ^ ((r + 1) * g) := by rw [← pow_mul, Nat.mul_comm]
    by_contra hgt
    have hlt : (pow2Hi g aHi er : ℚ) < (L[r] : ℚ) := by exact_mod_cast (by omega : pow2Hi g aHi er < L[r])
    have hpow_lt := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by positivity : (r + 1) * g ≠ 0)
    linarith
  -- Sum `listSigma Q = (L.map iota).sum = iota L[0] + ∑_{r=1}^{L.length-1} iota L[r]`
  have hsig_eq : listSigma Q = iota (listMax Q) +
      ∑ r ∈ Finset.Ico 1 L.length, iota (L.getD r 0) := by
    have hrev : listSigma Q = (L.map iota).sum := by
      unfold listSigma; rw [List.map_reverse, List.sum_reverse]
    rw [hrev, list_map_sum_eq_sum_range iota L]
    have hrange : Finset.range L.length = insert 0 (Finset.Ico 1 L.length) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), getD_eq_getElem L 0 hL_pos, hL0]
  rw [hsig_eq, htail_eq]
  apply Nat.add_le_add
  · unfold iota
    exact Nat.sub_le_sub_right (le_trans (Nat.monotone_primeCounting hM) (primeCounting_le_piPlus hM64)) 1
  · calc ∑ r ∈ Finset.Ico 1 L.length, iota (L.getD r 0)
        ≤ ∑ r ∈ Finset.Ico 1 L.length,
            (piPlus (pow2Hi g aHi ((r * g + j + 1 + r) / (r + 1))) - 1) := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [Finset.mem_Ico] at hr
          rw [getD_eq_getElem L 0 hr.2]
          unfold iota
          have hle := hLr_le_pow2Hi r hr.1 hr.2
          have h64' := hr64 r hr.1 (lt_of_lt_of_le hr.2 hlen_le_rEnd)
          exact Nat.sub_le_sub_right (le_trans (Nat.monotone_primeCounting hle)
            (primeCounting_le_piPlus h64')) 1
      _ ≤ ∑ r ∈ Finset.Ico 1 rEnd,
            (piPlus (pow2Hi g aHi ((r * g + j + 1 + r) / (r + 1))) - 1) :=
          Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hlen_le_rEnd)

/-- Exact classification of all nonempty sorted odd-prime lists `S` with `listW S < 4`:
there are exactly 6 such prefixes: `[3], [5], [7], [3,3], [3,5], [3,3,3]`. -/
lemma listW_lt_four_cases {S : List ℕ} (hS : IsOddPrimeList S) (hne : S ≠ []) (hW : listW S < 4) :
    S = [3] ∨ S = [5] ∨ S = [7] ∨ S = [3, 3] ∨ S = [3, 5] ∨ S = [3, 3, 3] := by
  have hlen_lt4 : S.length < 4 := by
    by_contra hge
    have h1 := listW_ge_three_halves_pow hS
    have h2 : (3 / 2 : ℚ) ^ 4 ≤ (3 / 2 : ℚ) ^ S.length :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (4 : ℚ) ≤ (3 / 2 : ℚ) ^ 4 := by norm_num
    linarith
  cases S with
  | nil => exact absurd rfl hne
  | cons p ps =>
    have hp := hS.2 p (by simp)
    cases ps with
    | nil =>
      unfold listW at hW
      simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
        zero_add, pow_one] at hW
      have hp_lt8 : p < 8 := by
        have : (p : ℚ) < 8 := by linarith
        exact_mod_cast this
      have hp_odd : p ≠ 4 ∧ p ≠ 6 := by
        constructor <;> (rintro rfl; exact absurd hp.1 (by decide))
      have hcases : p = 3 ∨ p = 5 ∨ p = 7 := by have := hp.2; omega
      rcases hcases with rfl | rfl | rfl <;> simp
    | cons q qs =>
      have hq := hS.2 q (by simp)
      have hpq : p ≤ q := (List.pairwise_cons.mp hS.1).1 q (by simp)
      cases qs with
      | nil =>
        unfold listW at hW
        simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
          Nat.cast_mul] at hW
        have hpq_lt16 : p * q < 16 := by
          have : ((p * q : ℕ) : ℚ) < 16 := by push_cast; linarith
          exact_mod_cast this
        have hp3 : p = 3 := by
          have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp.1 (by decide)
          have := hp.2
          by_contra hne3
          have hp5 : 5 ≤ p := by omega
          have h25 : 25 ≤ p * q := by nlinarith
          omega
        subst hp3
        have hq_le5 : q ≤ 5 := by omega
        have hq4 : q ≠ 4 := by rintro rfl; exact absurd hq.1 (by decide)
        have hcases : q = 3 ∨ q = 5 := by have := hq.2; omega
        rcases hcases with rfl | rfl <;> simp
      | cons r rs =>
        have hr := hS.2 r (by simp)
        have hqr : q ≤ r := (List.pairwise_cons.mp (List.pairwise_cons.mp hS.1).2).1 r (by simp)
        cases rs with
        | nil =>
          unfold listW at hW
          simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil,
            Nat.cast_mul] at hW
          have hpqr_lt32 : p * q * r < 32 := by
            have : ((p * q * r : ℕ) : ℚ) < 32 := by push_cast; linarith
            exact_mod_cast this
          have hp3 : p = 3 := by
            have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp.1 (by decide)
            have := hp.2
            by_contra hne3
            have hp5 : 5 ≤ p := by omega
            have hq5 : 5 ≤ q := by omega
            have hr5 : 5 ≤ r := by omega
            have h125 : 125 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp5 hq5) hr5
            omega
          subst hp3
          have hq3 : q = 3 := by
            have hq4 : q ≠ 4 := by rintro rfl; exact absurd hq.1 (by decide)
            have := hq.2
            by_contra hne3
            have hq5 : 5 ≤ q := by omega
            have hr5 : 5 ≤ r := by omega
            have h75 : 75 ≤ 3 * q * r := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) hq5) hr5
            omega
          subst hq3
          have hr3 : r = 3 := by have := hr.2; omega
          subst hr3
          simp
        | cons _ _ => simp at hlen_lt4; omega

/-- Count of heavy lists with fixed small-`V` prefix `S` and `listMax Q ≤ U`. -/
private lemma card_filter_dropLast_le {s : Finset (List ℕ)} {R : ℚ}
    (hs : ∀ Q ∈ s, IsHeavyQ R Q)
    (S : List ℕ) (pMin U off : ℕ)
    (hpMin : ∀ Q ∈ s, Q.dropLast = S → pMin ≤ listMax Q ∧ listMax Q ≤ U)
    (hoff : Nat.primeCounting (pMin - 1) = off) (hpMin1 : 1 ≤ pMin) (hU64 : U < 2 ^ 64) :
    (s.filter (fun Q => Q.dropLast = S)).card ≤ piPlus U - off := by
  set sf := s.filter (fun Q => Q.dropLast = S)
  have hinj : Set.InjOn (fun Q => Nat.primeCounting (listMax Q)) (sf : Set (List ℕ)) := by
    intro Q₁ h₁ Q₂ h₂ heq
    have h1s := (Finset.mem_filter.mp h₁).1
    have h2s := (Finset.mem_filter.mp h₂).1
    have h1d := (Finset.mem_filter.mp h₁).2
    have h2d := (Finset.mem_filter.mp h₂).2
    have h1ne : Q₁ ≠ [] := by intro h; have := (hs Q₁ h1s).2.1; simp [h] at this
    have h2ne : Q₂ ≠ [] := by intro h; have := (hs Q₂ h2s).2.1; simp [h] at this
    have hp1 : (listMax Q₁).Prime := ((hs Q₁ h1s).1.2 _ (listMax_mem h1ne)).1
    have hp2 : (listMax Q₂).Prime := ((hs Q₂ h2s).1.2 _ (listMax_mem h2ne)).1
    have hmax_eq : listMax Q₁ = listMax Q₂ := primeCounting_inj_on_primes hp1 hp2 heq
    rw [← List.dropLast_append_getLast h1ne, ← List.dropLast_append_getLast h2ne,
      h1d, h2d, ← listMax_eq_getLast h1ne, ← listMax_eq_getLast h2ne, hmax_eq]
  have hmaps : Set.MapsTo (fun Q => Nat.primeCounting (listMax Q)) (sf : Set (List ℕ))
      (Finset.Ioc off (piPlus U) : Set ℕ) := by
    intro Q hQ
    have hQs := (Finset.mem_filter.mp hQ).1
    have hQd := (Finset.mem_filter.mp hQ).2
    have hne : Q ≠ [] := by intro h; have := (hs Q hQs).2.1; simp [h] at this
    have hp : (listMax Q).Prime := ((hs Q hQs).1.2 _ (listMax_mem hne)).1
    obtain ⟨hge, hle⟩ := hpMin Q hQs hQd
    simp only [Finset.mem_coe, Finset.mem_Ioc]
    constructor
    · rw [← hoff]
      have hpred : pMin - 1 ≤ listMax Q - 1 := by omega
      have h1 : Nat.primeCounting (pMin - 1) ≤ Nat.primeCounting (listMax Q - 1) :=
        Nat.monotone_primeCounting hpred
      have h2 : Nat.primeCounting (listMax Q - 1) < Nat.primeCounting (listMax Q) := by
        have hsucc : (listMax Q - 1) + 1 = listMax Q := by have := hp.pos; omega
        unfold Nat.primeCounting Nat.primeCounting'
        rw [hsucc, Nat.count_succ]
        simp [hp]
      omega
    · exact le_trans (Nat.monotone_primeCounting hle) (primeCounting_le_piPlus hU64)
  have hcard := Finset.card_le_card_of_injOn (fun Q => Nat.primeCounting (listMax Q)) hmaps hinj
  simpa [Nat.card_Ioc] using hcard

/-- Exact small-`V` (`V(Q) < 4`) heavy upper bound `A_hi` from `sqrt_hi`. -/
def smallVBound (sqrtHi : ℕ) : ℕ :=
  (piPlus (817 * sqrtHi / 1000) - 1) +
  (piPlus (633 * sqrtHi / 1000) - 2) +
  (piPlus (535 * sqrtHi / 1000) - 3) +
  (piPlus (2 * sqrtHi / 3) - 1) +
  (piPlus (517 * sqrtHi / 1000) - 2) +
  (piPlus (545 * sqrtHi / 1000) - 1)

private lemma card_heavy_smallV_le {s : Finset (List ℕ)} {R : ℚ} {sqrtHi : ℕ}
    (hs : ∀ Q ∈ s, IsHeavyQ R Q)
    (hR_sq : R ≤ (sqrtHi : ℚ) ^ 2)
    (hsq64 : sqrtHi < 2 ^ 64) :
    (s.filter (fun Q => listV Q < 4)).card ≤ smallVBound sqrtHi := by
  have hbound_P : ∀ (Q : List ℕ) (vn vd num den : ℕ),
      IsHeavyQ R Q → 0 < vd → 0 < den → listV Q = (vn : ℚ) / (vd : ℚ) →
      vd * den ^ 2 ≤ vn * num ^ 2 → listMax Q ≤ num * sqrtHi / den := by
    intro Q vn vd num den hQ hvd hden hV hcoef
    have hP2 : ((vn : ℚ) / (vd : ℚ)) * (listMax Q : ℚ) ^ 2 ≤ (sqrtHi : ℚ) ^ 2 := by
      rw [← hV]; exact le_trans hQ.2.2 hR_sq
    have hP2' : (listMax Q : ℚ) ^ 2 * (den : ℚ) ^ 2 ≤ ((num : ℚ) * (sqrtHi : ℚ)) ^ 2 := by
      have hvd_pos : (0 : ℚ) < (vd : ℚ) := by exact_mod_cast hvd
      have h1 : (vn : ℚ) * (listMax Q : ℚ) ^ 2 ≤ (vd : ℚ) * (sqrtHi : ℚ) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hvd_pos] at hP2; linarith
      have h2 : (vd : ℚ) * (den : ℚ) ^ 2 ≤ (vn : ℚ) * (num : ℚ) ^ 2 := by exact_mod_cast hcoef
      have hvn_pos : (0 : ℚ) < (vn : ℚ) := by
        have := listV_pos hQ.1
        rw [hV, div_pos_iff_of_pos_right hvd_pos] at this
        exact this
      have h3 : (vn : ℚ) * ((listMax Q : ℚ) ^ 2 * (den : ℚ) ^ 2) ≤
          (vn : ℚ) * ((num : ℚ) * (sqrtHi : ℚ)) ^ 2 := by
        calc (vn : ℚ) * ((listMax Q : ℚ) ^ 2 * (den : ℚ) ^ 2)
            = ((vn : ℚ) * (listMax Q : ℚ) ^ 2) * (den : ℚ) ^ 2 := by ring
          _ ≤ ((vd : ℚ) * (sqrtHi : ℚ) ^ 2) * (den : ℚ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((vd : ℚ) * (den : ℚ) ^ 2) * (sqrtHi : ℚ) ^ 2 := by ring
          _ ≤ ((vn : ℚ) * (num : ℚ) ^ 2) * (sqrtHi : ℚ) ^ 2 :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (vn : ℚ) * ((num : ℚ) * (sqrtHi : ℚ)) ^ 2 := by ring
      exact le_of_mul_le_mul_left h3 hvn_pos
    have hP_le : (listMax Q : ℚ) * (den : ℚ) ≤ (num : ℚ) * (sqrtHi : ℚ) := by
      by_contra hgt
      have hlt : (num : ℚ) * (sqrtHi : ℚ) < (listMax Q : ℚ) * (den : ℚ) := by linarith
      have hsq_lt : ((num : ℚ) * (sqrtHi : ℚ)) ^ 2 < ((listMax Q : ℚ) * (den : ℚ)) ^ 2 :=
        pow_lt_pow_left₀ hlt (by positivity) (by decide)
      rw [mul_pow] at hsq_lt
      linarith
    have hnat : listMax Q * den ≤ num * sqrtHi := by exact_mod_cast hP_le
    exact (Nat.le_div_iff_mul_le hden).mpr hnat
  have hge_last : ∀ (Q : List ℕ) (S : List ℕ) (pMin : ℕ),
      IsHeavyQ R Q → Q.dropLast = S → pMin ∈ S → pMin ≤ listMax Q := by
    intro Q S pMin hQ hdl hmem
    exact le_listMax_of_mem hQ.1.1 (List.dropLast_sublist Q |>.subset (hdl ▸ hmem))
  have hsub : s.filter (fun Q => listV Q < 4) ⊆
      s.filter (fun Q => Q.dropLast = [3]) ∪
      s.filter (fun Q => Q.dropLast = [5]) ∪
      s.filter (fun Q => Q.dropLast = [7]) ∪
      s.filter (fun Q => Q.dropLast = [3, 3]) ∪
      s.filter (fun Q => Q.dropLast = [3, 5]) ∪
      s.filter (fun Q => Q.dropLast = [3, 3, 3]) := by
    intro Q hQ
    have hQs := (Finset.mem_filter.mp hQ).1
    have hVlt := (Finset.mem_filter.mp hQ).2
    have hQH := hs Q hQs
    have hdl_ne : Q.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_dropLast, List.length_nil] at this; have := hQH.2.1; omega
    have hcases := listW_lt_four_cases (isOddPrimeList_dropLast hQH.1) hdl_ne hVlt
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hcases with h | h | h | h | h | h
    · left; left; left; left; left; exact ⟨hQs, h⟩
    · left; left; left; left; right; exact ⟨hQs, h⟩
    · left; left; left; right; exact ⟨hQs, h⟩
    · left; left; right; exact ⟨hQs, h⟩
    · left; right; exact ⟨hQs, h⟩
    · right; exact ⟨hQs, h⟩
  have hc_union : (s.filter (fun Q => listV Q < 4)).card ≤
      (s.filter (fun Q => Q.dropLast = [3])).card +
      (s.filter (fun Q => Q.dropLast = [5])).card +
      (s.filter (fun Q => Q.dropLast = [7])).card +
      (s.filter (fun Q => Q.dropLast = [3, 3])).card +
      (s.filter (fun Q => Q.dropLast = [3, 5])).card +
      (s.filter (fun Q => Q.dropLast = [3, 3, 3])).card := by
    have h1 := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (s.filter (fun Q => Q.dropLast = [3]) ∪
      s.filter (fun Q => Q.dropLast = [5]) ∪ s.filter (fun Q => Q.dropLast = [7]) ∪
      s.filter (fun Q => Q.dropLast = [3, 3]) ∪ s.filter (fun Q => Q.dropLast = [3, 5]))
      (s.filter (fun Q => Q.dropLast = [3, 3, 3]))
    have hu2 := Finset.card_union_le (s.filter (fun Q => Q.dropLast = [3]) ∪
      s.filter (fun Q => Q.dropLast = [5]) ∪ s.filter (fun Q => Q.dropLast = [7]) ∪
      s.filter (fun Q => Q.dropLast = [3, 3])) (s.filter (fun Q => Q.dropLast = [3, 5]))
    have hu3 := Finset.card_union_le (s.filter (fun Q => Q.dropLast = [3]) ∪
      s.filter (fun Q => Q.dropLast = [5]) ∪ s.filter (fun Q => Q.dropLast = [7]))
      (s.filter (fun Q => Q.dropLast = [3, 3]))
    have hu4 := Finset.card_union_le (s.filter (fun Q => Q.dropLast = [3]) ∪
      s.filter (fun Q => Q.dropLast = [5])) (s.filter (fun Q => Q.dropLast = [7]))
    have hu5 := Finset.card_union_le (s.filter (fun Q => Q.dropLast = [3]))
      (s.filter (fun Q => Q.dropLast = [5]))
    omega
  have hc1 : (s.filter (fun Q => Q.dropLast = [3])).card ≤ piPlus (817 * sqrtHi / 1000) - 1 :=
    card_filter_dropLast_le hs [3] 3 (817 * sqrtHi / 1000) 1
      (fun Q hQ hdl => ⟨hge_last Q [3] 3 (hs Q hQ) hdl (by simp),
        hbound_P Q 3 2 817 1000 (hs Q hQ) (by decide) (by decide)
          (by unfold listV listW; rw [hdl]; norm_num) (by decide)⟩)
      (by decide) (by decide) (by omega)
  have hc2 : (s.filter (fun Q => Q.dropLast = [5])).card ≤ piPlus (633 * sqrtHi / 1000) - 2 :=
    card_filter_dropLast_le hs [5] 5 (633 * sqrtHi / 1000) 2
      (fun Q hQ hdl => ⟨hge_last Q [5] 5 (hs Q hQ) hdl (by simp),
        hbound_P Q 5 2 633 1000 (hs Q hQ) (by decide) (by decide)
          (by unfold listV listW; rw [hdl]; norm_num) (by decide)⟩)
      (by decide) (by decide) (by omega)
  have hc3 : (s.filter (fun Q => Q.dropLast = [7])).card ≤ piPlus (535 * sqrtHi / 1000) - 3 :=
    card_filter_dropLast_le hs [7] 7 (535 * sqrtHi / 1000) 3
      (fun Q hQ hdl => ⟨hge_last Q [7] 7 (hs Q hQ) hdl (by simp),
        hbound_P Q 7 2 535 1000 (hs Q hQ) (by decide) (by decide)
          (by unfold listV listW; rw [hdl]; norm_num) (by decide)⟩)
      (by decide) (by decide) (by omega)
  have hc4 : (s.filter (fun Q => Q.dropLast = [3, 3])).card ≤ piPlus (2 * sqrtHi / 3) - 1 :=
    card_filter_dropLast_le hs [3, 3] 3 (2 * sqrtHi / 3) 1
      (fun Q hQ hdl => ⟨hge_last Q [3, 3] 3 (hs Q hQ) hdl (by simp),
        hbound_P Q 9 4 2 3 (hs Q hQ) (by decide) (by decide)
          (by unfold listV listW; rw [hdl]; norm_num) (by decide)⟩)
      (by decide) (by decide) (by omega)
  have hc5 : (s.filter (fun Q => Q.dropLast = [3, 5])).card ≤ piPlus (517 * sqrtHi / 1000) - 2 :=
    card_filter_dropLast_le hs [3, 5] 5 (517 * sqrtHi / 1000) 2
      (fun Q hQ hdl => ⟨hge_last Q [3, 5] 5 (hs Q hQ) hdl (by simp),
        hbound_P Q 15 4 517 1000 (hs Q hQ) (by decide) (by decide)
          (by unfold listV listW; rw [hdl]; norm_num) (by decide)⟩)
      (by decide) (by decide) (by omega)
  have hc6 : (s.filter (fun Q => Q.dropLast = [3, 3, 3])).card ≤ piPlus (545 * sqrtHi / 1000) - 1 :=
    card_filter_dropLast_le hs [3, 3, 3] 3 (545 * sqrtHi / 1000) 1
      (fun Q hQ hdl => ⟨hge_last Q [3, 3, 3] 3 (hs Q hQ) hdl (by simp),
        hbound_P Q 27 8 545 1000 (hs Q hQ) (by decide) (by decide)
          (by unfold listV listW; rw [hdl]; norm_num) (by decide)⟩)
      (by decide) (by decide) (by omega)
  unfold smallVBound
  omega

/-- Single bin verification for `j ∈ [E_start * g, E_end * g)`. -/
def checkBin (g : ℕ) (aLo aHi hist : List ℕ) (j : ℕ) : Bool :=
  let Rlo := pow2Lo g aLo j
  let Rhi := pow2Hi g aHi (j + 1)
  let sqrtHi := pow2Hi g aHi ((j + 2) / 2)
  let lim64 := 1 <<< 64
  if decide (Rlo < lim64 ∧ Rhi < lim64 ∧ sqrtHi < lim64 ∧ 2 * Rhi / 3 < lim64) then
    match lightTailSum g j Rhi aHi with
    | none => false
    | some tail =>
      let betaHi := piPlus sqrtHi + 1
      let Blo := piMinus Rlo
      let Ghi := betaHi + (piPlus (2 * Rhi / 3) - 1) + tail
      let Ahi := smallVBound sqrtHi
      let Chi := natMax (betaHi + (piPlus (Rhi / 4) - 1) + tail) (piPlus (Rhi / 4))
      let Hhi := hist.getD (j + 1) 0
      decide (Chi ≤ Ghi ∧ Ghi + Ahi ≤ Blo ∧ Chi + Hhi ≤ Blo)
  else false

/-- Full block certificate checker for `[2^{E_start}, 2^{E_end}]` on grid `g`. -/
def checkHCBlock (g E_start E_end : ℕ) (aLo aHi : List ℕ) : Bool :=
  let Jmin := E_start * g
  let Jmax := E_end * g
  let bmax := (Jmax - 2 * g) / 2
  let lim64 := 1 <<< 64
  decide (2 ≤ g ∧ 2 ≤ E_start ∧ E_start < E_end) &&
  checkPow2Table g aLo aHi &&
  (List.range (bmax + 1)).all (fun b => decide (pow2Hi g aHi (g + b + 1) - 1 < lim64)) &&
  let hist := computeHist g Jmax aHi
  (List.range (Jmax - Jmin)).all (fun d => checkBin g aLo aHi hist (Jmin + d))

/-- Lemma 7.5: Soundness of `checkHCBlock`: a single `decide +kernel` certificate proves the
sharp chromatic upper bound across the entire continuous interval `[2^{E_start}, 2^{E_end}]`. -/
theorem hc_block_upper {g E_start E_end : ℕ} {aLo aHi : List ℕ}
    (hcheck : checkHCBlock g E_start E_end aLo aHi = true)
    {n k : ℕ}
    (hlo : (2 : ℚ) ^ E_start ≤ (n : ℚ) / (2 : ℚ) ^ k)
    (hhi : (n : ℚ) / (2 : ℚ) ^ k ≤ (2 : ℚ) ^ E_end) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  unfold checkHCBlock at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hg2, hEs2, hEsLt⟩, htab⟩, h64b⟩, hbins⟩
  have hg : 0 < g := by omega
  set Jmin := E_start * g
  set Jmax := E_end * g
  set R : ℚ := (n : ℚ) / (2 : ℚ) ^ k
  set Rnat : ℕ := n / 2 ^ k
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hlo
  have hJmin_lt : Jmin < Jmax := Nat.mul_lt_mul_of_pos_right hEsLt hg
  have h2g_le_Jmax : 2 * g ≤ Jmax := Nat.mul_le_mul_right g (by omega)
  have hRg_lo : (2 : ℚ) ^ Jmin ≤ R ^ g := by
    calc (2 : ℚ) ^ Jmin = ((2 : ℚ) ^ E_start) ^ g := by rw [← pow_mul]
      _ ≤ R ^ g := pow_le_pow_left₀ (by positivity) hlo g
  have hRg_hi : R ^ g ≤ (2 : ℚ) ^ Jmax := by
    calc R ^ g ≤ ((2 : ℚ) ^ E_end) ^ g := pow_le_pow_left₀ (le_of_lt hR_pos) hhi g
      _ = (2 : ℚ) ^ Jmax := by rw [← pow_mul]
  -- Choose the largest `j` in `[Jmin, Jmax)` with `2^j ≤ R^g`. Then `R^g ≤ 2^(j+1)`.
  let bins := (Finset.Ico Jmin Jmax).filter (fun i => (2 : ℚ) ^ i ≤ R ^ g)
  have hJmin_mem : Jmin ∈ bins := by
    simp only [bins, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_rfl, hJmin_lt⟩, hRg_lo⟩
  set j := bins.max' ⟨Jmin, hJmin_mem⟩
  have hj_mem : j ∈ bins := Finset.max'_mem bins ⟨Jmin, hJmin_mem⟩
  have hj_lo : Jmin ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj_mem).1).1
  have hj_lt : j < Jmax := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj_mem).1).2
  have hj_pow_lo : (2 : ℚ) ^ j ≤ R ^ g := (Finset.mem_filter.mp hj_mem).2
  have hj_pow_hi : R ^ g ≤ (2 : ℚ) ^ (j + 1) := by
    by_cases hlast : j + 1 = Jmax
    · rw [hlast]; exact hRg_hi
    · have hnot : j + 1 ∉ bins := fun hm => by
        have := Finset.le_max' bins (j + 1) hm
        omega
      simp only [bins, Finset.mem_filter, Finset.mem_Ico] at hnot
      have hin : Jmin ≤ j + 1 ∧ j + 1 < Jmax := ⟨by omega, by omega⟩
      have hgt : ¬ (2 : ℚ) ^ (j + 1) ≤ R ^ g := fun hle => hnot ⟨hin, hle⟩
      linarith
  -- Extract the verified bin check for `j`
  have hbin_j : checkBin g aLo aHi (computeHist g Jmax aHi) j = true := by
    have hd := List.all_eq_true.mp hbins (j - Jmin) (List.mem_range.mpr (by omega))
    rwa [show Jmin + (j - Jmin) = j by omega] at hd
  unfold checkBin at hbin_j
  set Rlo := pow2Lo g aLo j
  set Rhi := pow2Hi g aHi (j + 1)
  set sqrtHi := pow2Hi g aHi ((j + 2) / 2)
  have hsh64 : (1 <<< 64 : ℕ) = 2 ^ 64 := by decide
  dsimp only at hbin_j
  rw [hsh64] at hbin_j
  split_ifs at hbin_j with hlim
  · simp only [decide_eq_true_eq] at hlim
    rcases hlim with ⟨hRlo64, hRhi64, hsq64, h2R364⟩
    cases htail : lightTailSum g j Rhi aHi with
    | none => simp [htail] at hbin_j
    | some tail =>
      simp only [htail, decide_eq_true_eq] at hbin_j
      rcases hbin_j with ⟨hCG, hGA, hCH⟩
      set betaHi := piPlus sqrtHi + 1
      set Blo := piMinus Rlo
      set Ghi := betaHi + (piPlus (2 * Rhi / 3) - 1) + tail
      set Ahi := smallVBound sqrtHi
      set Chi := natMax (betaHi + (piPlus (Rhi / 4) - 1) + tail) (piPlus (Rhi / 4))
      set Hhi := (computeHist g Jmax aHi).getD (j + 1) 0
      -- Establish `Rlo ≤ Rnat`, `R ≤ Rhi`, `R ≤ sqrtHi^2`, `Nat.sqrt Rnat ≤ sqrtHi`
      have hRlo_le_R : (Rlo : ℚ) ≤ R := by
        have h1 : (Rlo : ℚ) ^ g ≤ R ^ g := le_trans (pow2Lo_pow_le htab j) hj_pow_lo
        by_contra hgt
        have hlt : R < (Rlo : ℚ) := by linarith
        have := pow_lt_pow_left₀ hlt (le_of_lt hR_pos) hg.ne'
        linarith
      have hRlo_le_Rnat : Rlo ≤ Rnat := by
        have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
        have hmul : (Rlo : ℚ) * (2 : ℚ) ^ k ≤ (n : ℚ) := (le_div_iff₀ h2k_pos).mp hRlo_le_R
        have hnat : Rlo * 2 ^ k ≤ n := by exact_mod_cast hmul
        exact (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) k)).mpr hnat
      have hR_le_Rhi : R ≤ (Rhi : ℚ) := by
        have h1 : R ^ g ≤ (Rhi : ℚ) ^ g := le_trans hj_pow_hi (pow2_le_pow2Hi_pow htab (j + 1))
        by_contra hgt
        have hlt : (Rhi : ℚ) < R := by linarith
        have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) hg.ne'
        linarith
      have hR_le_sq : R ≤ (sqrtHi : ℚ) ^ 2 := by
        have h2j : j + 1 ≤ 2 * ((j + 2) / 2) := by omega
        have h1 : R ^ g ≤ ((sqrtHi : ℚ) ^ 2) ^ g := by
          calc R ^ g ≤ (2 : ℚ) ^ (j + 1) := hj_pow_hi
            _ ≤ (2 : ℚ) ^ (2 * ((j + 2) / 2)) := pow_le_pow_right₀ (by norm_num) h2j
            _ = ((2 : ℚ) ^ ((j + 2) / 2)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
            _ ≤ ((sqrtHi : ℚ) ^ g) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (pow2_le_pow2Hi_pow htab ((j + 2) / 2)) 2
            _ = ((sqrtHi : ℚ) ^ 2) ^ g := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        by_contra hgt
        have hlt : (sqrtHi : ℚ) ^ 2 < R := by linarith
        have := pow_lt_pow_left₀ hlt (by positivity) hg.ne'
        linarith
      have hsqrt_le : Nat.sqrt Rnat ≤ sqrtHi := by
        have hRnat_le_R : (Rnat : ℚ) ≤ R := by
          rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
          exact_mod_cast Nat.div_mul_le_self n (2 ^ k)
        have hRnat_le_sq : Rnat ≤ sqrtHi * sqrtHi := by
          have hq : (Rnat : ℚ) ≤ (sqrtHi : ℚ) ^ 2 := le_trans hRnat_le_R hR_le_sq
          rw [sq] at hq; exact_mod_cast hq
        exact le_trans (Nat.sqrt_le_sqrt hRnat_le_sq) (by rw [Nat.sqrt_eq])
      have hBlo_le_B : Blo ≤ Nat.primeCounting (n / 2 ^ k) :=
        le_trans (piMinus_le_primeCounting hRlo64) (Nat.monotone_primeCounting hRlo_le_Rnat)
      have hbeta_le : Nat.primeCounting (Nat.sqrt (n / 2 ^ k)) + 1 ≤ betaHi :=
        Nat.add_le_add_right (le_trans (Nat.monotone_primeCounting hsqrt_le)
          (primeCounting_le_piPlus hsq64)) 1
      have hGhi_eq : Ghi = betaHi + (piPlus (2 * Rhi / 3) - 1) + tail := rfl
      have hbeta_ge1 : 1 ≤ betaHi := by dsimp only [betaHi]; omega
      have h64b' : ∀ b ≤ (Jmax - 2 * g) / 2, pow2Hi g aHi (g + b + 1) - 1 < 2 ^ 64 := by
        intro b hb
        have hrec := List.all_eq_true.mp h64b b (List.mem_range.mpr (by omega))
        simp only [decide_eq_true_eq] at hrec
        rwa [hsh64] at hrec
      have hRhi4_64 : Rhi / 4 < 2 ^ 64 := by omega
      -- Apply the k-free master reduction (`fourClass_upper_of_kfree`) with two-threshold `T`
      have hR_ge2 : 2 * 2 ^ k ≤ n := by
        have h1 : (2 : ℚ) ≤ R := by
          have hpow : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ E_start := pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using le_trans hpow hlo
        have hmul : (2 : ℚ) * (2 : ℚ) ^ k ≤ (n : ℚ) :=
          (le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)).mp h1
        exact_mod_cast hmul
      let T : List ℕ → ℕ := fun Q => if listV Q < 4 then Ghi else Chi
      apply fourClass_upper_of_kfree n k hR_ge2 T
      · -- `hlight`
        intro Q_L hQL
        have hmax : listMax Q_L ≤ 2 * Rhi / 3 := by
          have h1 := listMax_le_two_thirds_of_isLightQ hQL
          have h2 : (listMax Q_L : ℚ) * 3 ≤ 2 * (Rhi : ℚ) := by linarith
          have h3 : listMax Q_L * 3 ≤ 2 * Rhi := by exact_mod_cast h2
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr h3
        have hsig := listSigma_le_lightTailSum hg htab hR_pos hR_le_Rhi hj_pow_hi h2R364 htail hQL hmax
        omega
      · -- `hT_light`
        intro Q_H hQH Q_L hQL hmax_le
        dsimp only [T]
        split_ifs with hV4
        · have hmax : listMax Q_L ≤ 2 * Rhi / 3 := by
            have h1 := listMax_le_two_thirds_of_isLightQ hQL
            have h2 : (listMax Q_L : ℚ) * 3 ≤ 2 * (Rhi : ℚ) := by linarith
            have h3 : listMax Q_L * 3 ≤ 2 * Rhi := by exact_mod_cast h2
            exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr h3
          have hsig := listSigma_le_lightTailSum hg htab hR_pos hR_le_Rhi hj_pow_hi h2R364 htail hQL hmax
          omega
        · have hVge4 : (4 : ℚ) ≤ listV Q_H := by linarith
          have hmax : listMax Q_L ≤ Rhi / 4 := by
            have h1 : R / listV Q_H ≤ (Rhi : ℚ) / 4 := by
              calc R / listV Q_H ≤ (Rhi : ℚ) / listV Q_H :=
                    div_le_div_of_nonneg_right hR_le_Rhi (le_of_lt (listV_pos hQH.1))
                _ ≤ (Rhi : ℚ) / 4 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hVge4
            have h2 : (listMax Q_L : ℚ) * 4 ≤ (Rhi : ℚ) := by linarith
            have h3 : listMax Q_L * 4 ≤ Rhi := by exact_mod_cast h2
            exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h3
          have hsig := listSigma_le_lightTailSum hg htab hR_pos hR_le_Rhi hj_pow_hi hRhi4_64 htail hQL hmax
          have hChi_ge : betaHi + (piPlus (Rhi / 4) - 1) + tail ≤ Chi := by
            dsimp only [Chi]; rw [natMax_eq_max]; exact le_max_left _ _
          omega
      · -- `hT_core`
        intro Q_H hQH
        dsimp only [T]
        split_ifs with hV4
        · have hVge : (3 / 2 : ℚ) ≤ listV Q_H := listV_ge_three_halves hQH.1 hQH.2.1
          have hfl_le : Nat.floor (R / listV Q_H) ≤ 2 * Rhi / 3 := by
            have h1 : R / listV Q_H ≤ 2 * (Rhi : ℚ) / 3 := by
              calc R / listV Q_H ≤ (Rhi : ℚ) / listV Q_H :=
                    div_le_div_of_nonneg_right hR_le_Rhi (le_of_lt (listV_pos hQH.1))
                _ ≤ (Rhi : ℚ) / (3 / 2 : ℚ) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hVge
                _ = 2 * (Rhi : ℚ) / 3 := by ring
            have h2 : (Nat.floor (R / listV Q_H) : ℚ) ≤ 2 * (Rhi : ℚ) / 3 :=
              le_trans (Nat.floor_le (by have := listV_pos hQH.1; positivity)) h1
            have h3 : Nat.floor (R / listV Q_H) * 3 ≤ 2 * Rhi := by
              have : (Nat.floor (R / listV Q_H) : ℚ) * 3 ≤ 2 * (Rhi : ℚ) := by linarith
              exact_mod_cast this
            exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr h3
          have hpi : Nat.primeCounting (Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H)) ≤ piPlus (2 * Rhi / 3) :=
            le_trans (Nat.monotone_primeCounting hfl_le) (primeCounting_le_piPlus h2R364)
          have hbeta1 : 1 ≤ betaHi := by dsimp only [betaHi]; omega
          omega
        · have hVge4 : (4 : ℚ) ≤ listV Q_H := by linarith
          have hfl_le : Nat.floor (R / listV Q_H) ≤ Rhi / 4 := by
            have h1 : R / listV Q_H ≤ (Rhi : ℚ) / 4 := by
              calc R / listV Q_H ≤ (Rhi : ℚ) / listV Q_H :=
                    div_le_div_of_nonneg_right hR_le_Rhi (le_of_lt (listV_pos hQH.1))
                _ ≤ (Rhi : ℚ) / 4 :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hVge4
            have h2 : (Nat.floor (R / listV Q_H) : ℚ) ≤ (Rhi : ℚ) / 4 :=
              le_trans (Nat.floor_le (by have := listV_pos hQH.1; positivity)) h1
            have h3 : Nat.floor (R / listV Q_H) * 4 ≤ Rhi := by
              have : (Nat.floor (R / listV Q_H) : ℚ) * 4 ≤ (Rhi : ℚ) := by linarith
              exact_mod_cast this
            exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h3
          have hpi : Nat.primeCounting (Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H)) ≤ piPlus (Rhi / 4) :=
            le_trans (Nat.monotone_primeCounting hfl_le) (primeCounting_le_piPlus hRhi4_64)
          have hChi_ge : piPlus (Rhi / 4) ≤ Chi := by
            dsimp only [Chi]; rw [natMax_eq_max]; exact le_max_right _ _
          omega
      · -- `hT_comp`
        intro Q_H _
        dsimp only [T]
        have hChi_ge : betaHi + (piPlus (Rhi / 4) - 1) + tail ≤ Chi := by
          dsimp only [Chi]; rw [natMax_eq_max]; exact le_max_left _ _
        split_ifs <;> omega
      · -- `hHall`
        intro s hs Q₀ _
        have hs_H : s.card ≤ Hhi :=
          card_heavy_le_computeHist hg2 htab h2g_le_Jmax (by omega) h64b' hR_pos hj_pow_hi s hs
        dsimp only [T]
        by_cases hV0 : listV Q₀ < 4
        · simp only [hV0, ↓reduceIte]
          by_cases hCG_eq : Chi = Ghi
          · have h1 : (s.filter (fun Q => Ghi ≤ if listV Q < 4 then Ghi else Chi)).card ≤ s.card :=
              Finset.card_filter_le _ _
            omega
          · have hlt : Chi < Ghi := by omega
            have hsub : s.filter (fun Q => Ghi ≤ if listV Q < 4 then Ghi else Chi) ⊆
                s.filter (fun Q => listV Q < 4) := by
              intro Q hQ
              simp only [Finset.mem_filter] at hQ ⊢
              refine ⟨hQ.1, ?_⟩
              by_contra hnot
              have hle := hQ.2
              simp only [hnot, ↓reduceIte] at hle
              omega
            have hc := le_trans (Finset.card_le_card hsub) (card_heavy_smallV_le hs hR_le_sq hsq64)
            omega
        · simp only [hV0, ↓reduceIte]
          have h1 : (s.filter (fun Q => Chi ≤ if listV Q < 4 then Ghi else Chi)).card ≤ s.card :=
            Finset.card_filter_le _ _
          omega

end GcdOmegaGraphChromaticNumber.HistCheck
