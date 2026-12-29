/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.PrimeSieve
public import GcdOmegaGraphChromaticNumber.FourClass
import Mathlib.Tactic.Linarith

/-!
# Section 3: Pure-kernel plateau certificate checker (`2 ≤ n / 2^k < 211`)

Verifies plateau colourings on `I(2^K * q - 1, K)` in factored form `(v2, sortedOddPrimes)`
without ever calling `Nat.gcd` or `primeFactorsList` inside `decide +kernel`, then combines
with `plateau_scaling` (Lemma 3.2) to prove

  `2 ≤ n / 2^k → n / 2^k < 211 → (graph n k).chromaticNumber ≤ π(n / 2^k) + 1`.

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.Plateaus

open GcdOmegaGraphChromaticNumber.PrimeSieve

/-! ## Section 1: Factored `Ω(gcd(u, v))` via `commonCount` -/

/-- Structurally recursive inner loop for `commonCount` (100% kernel-reducible, no `Acc.rec`). -/
def commonCountAux (a : ℕ) (goA : List ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs =>
    if a == b then 1 + goA bs
    else if a < b then goA (b :: bs)
    else commonCountAux a goA bs

/-- Multiset intersection cardinality of two sorted lists of `ℕ` (structurally recursive). -/
def commonCount : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | a :: as, bs => commonCountAux a (commonCount as) bs

lemma commonCount_nil_right (l : List ℕ) : commonCount l [] = 0 := by
  cases l <;> rfl

lemma commonCount_cons_cons (a : ℕ) (as : List ℕ) (b : ℕ) (bs : List ℕ) :
    commonCount (a :: as) (b :: bs) =
      if a == b then 1 + commonCount as bs
      else if a < b then commonCount as (b :: bs)
      else commonCount (a :: as) bs := rfl

lemma commonCount_symm (l₁ l₂ : List ℕ) : commonCount l₁ l₂ = commonCount l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil => rw [commonCount_nil_right]; rfl
  | cons a as ih =>
    induction l₂ with
    | nil => rw [commonCount_nil_right]; rfl
    | cons b bs ih2 =>
      rw [commonCount_cons_cons, commonCount_cons_cons]
      by_cases hab : a = b
      · subst hab; simp [ih bs]
      · have hba : b ≠ a := Ne.symm hab
        have h1 : (a == b) = false := beq_false_of_ne hab
        have h2 : (b == a) = false := beq_false_of_ne hba
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a < b
        · have hnot : ¬ b < a := by omega
          simp only [hlt, hnot, ↓reduceIte]
          exact ih (b :: bs)
        · have hgt : b < a := by omega
          simp only [hlt, hgt, ↓reduceIte]
          exact ih2

private lemma prod_pos_of_isOddPrimeList {L : List ℕ} (hL : IsOddPrimeList L) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    have hp := (hL.2 p (by simp)).1.pos
    have hps := ih ⟨(List.pairwise_cons.mp hL.1).2, fun q hq => hL.2 q (List.mem_cons_of_mem _ hq)⟩
    exact Nat.mul_pos hp hps

private lemma not_two_dvd_prod_of_isOddPrimeList {L : List ℕ} (hL : IsOddPrimeList L) :
    ¬ 2 ∣ L.prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    intro hdvd
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hdvd with h2p | h2ps
    · have hp := hL.2 p (by simp)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp h2p
      omega
    · exact ih ⟨(List.pairwise_cons.mp hL.1).2, fun q hq => hL.2 q (List.mem_cons_of_mem _ hq)⟩ h2ps

private lemma not_dvd_prod_of_lt_all {p : ℕ} (hp : p.Prime) {L : List ℕ} (hL : IsOddPrimeList L)
    (hlt : ∀ q ∈ L, p < q) : ¬ p ∣ L.prod := by
  induction L with
  | nil =>
    intro h; simp only [List.prod_nil] at h; have := Nat.le_of_dvd (by decide) h; have := hp.two_le; omega
  | cons q qs ih =>
    rw [List.prod_cons]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpq | hpqs
    · have hq := (hL.2 q (by simp)).1
      have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      have := hlt q (by simp)
      omega
    · exact ih ⟨(List.pairwise_cons.mp hL.1).2, fun r hr => hL.2 r (List.mem_cons_of_mem _ hr)⟩
        (fun r hr => hlt r (List.mem_cons_of_mem _ hr)) hpqs

private lemma omega_gcd_odd_lists (ps₁ ps₂ : List ℕ)
    (h₁ : IsOddPrimeList ps₁) (h₂ : IsOddPrimeList ps₂) :
    (Nat.gcd ps₁.prod ps₂.prod).primeFactorsList.length = commonCount ps₁ ps₂ := by
  induction ps₁ generalizing ps₂ with
  | nil =>
    simp [commonCount]
  | cons a as ih =>
    induction ps₂ with
    | nil => simp [commonCount_nil_right]
    | cons b bs ih2 =>
      have ha_pr := (h₁.2 a (by simp)).1
      have hb_pr := (h₂.2 b (by simp)).1
      have has : IsOddPrimeList as :=
        ⟨(List.pairwise_cons.mp h₁.1).2, fun q hq => h₁.2 q (List.mem_cons_of_mem _ hq)⟩
      have hbs : IsOddPrimeList bs :=
        ⟨(List.pairwise_cons.mp h₂.1).2, fun q hq => h₂.2 q (List.mem_cons_of_mem _ hq)⟩
      rw [commonCount_cons_cons]
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte, List.prod_cons, Nat.gcd_mul_left]
        have hg_pos : 0 < Nat.gcd as.prod bs.prod :=
          Nat.gcd_pos_of_pos_left _ (prod_pos_of_isOddPrimeList has)
        rw [omega_mul ha_pr.ne_zero hg_pos.ne', omega_prime ha_pr, ih bs has hbs]
      · have hne : (a == b) = false := beq_false_of_ne hab
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a < b
        · simp only [hlt, ↓reduceIte, List.prod_cons]
          have hlt_all : ∀ q ∈ b :: bs, a < q := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hqbs
            · exact hlt
            · have hb_le := (List.pairwise_cons.mp h₂.1).1 q hqbs
              omega
          have hndvd : ¬ a ∣ (b :: bs).prod := not_dvd_prod_of_lt_all ha_pr h₂ hlt_all
          have hcop : Nat.Coprime a (b :: bs).prod := ha_pr.coprime_iff_not_dvd.mpr hndvd
          have hgcd : Nat.gcd (a * as.prod) (b * bs.prod) = Nat.gcd as.prod (b * bs.prod) := by
            have := hcop.gcd_mul_left_cancel as.prod
            simpa [List.prod_cons] using this
          rw [hgcd]
          simpa [List.prod_cons] using ih (b :: bs) has h₂
        · have hgt : b < a := by omega
          simp only [hlt, ↓reduceIte, List.prod_cons]
          have hgt_all : ∀ q ∈ a :: as, b < q := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hqas
            · exact hgt
            · have ha_le := (List.pairwise_cons.mp h₁.1).1 q hqas
              omega
          have hndvd : ¬ b ∣ (a :: as).prod := not_dvd_prod_of_lt_all hb_pr h₁ hgt_all
          have hcop : Nat.Coprime b (a :: as).prod := hb_pr.coprime_iff_not_dvd.mpr hndvd
          have hgcd : Nat.gcd (a * as.prod) (b * bs.prod) = Nat.gcd (a * as.prod) bs.prod := by
            rw [Nat.gcd_comm, show Nat.gcd (b * bs.prod) (a * as.prod) = Nat.gcd bs.prod (a * as.prod)
              by simpa [List.prod_cons] using hcop.gcd_mul_left_cancel bs.prod, Nat.gcd_comm]
          rw [hgcd]
          simpa [List.prod_cons] using ih2 hbs

/-- Factored `Ω(gcd(2^v1 * ps1.prod, 2^v2 * ps2.prod)) = min v1 v2 + commonCount ps1 ps2`. -/
theorem omega_gcd_factored {v₁ v₂ : ℕ} {ps₁ ps₂ : List ℕ}
    (h₁ : IsOddPrimeList ps₁) (h₂ : IsOddPrimeList ps₂) :
    (Nat.gcd (2 ^ v₁ * ps₁.prod) (2 ^ v₂ * ps₂.prod)).primeFactorsList.length =
      min v₁ v₂ + commonCount ps₁ ps₂ := by
  set m := min v₁ v₂
  set d₁ := v₁ - m
  set d₂ := v₂ - m
  have hv1 : 2 ^ v₁ * ps₁.prod = 2 ^ m * (2 ^ d₁ * ps₁.prod) := by
    rw [← Nat.mul_assoc, ← pow_add, show m + d₁ = v₁ by omega]
  have hv2 : 2 ^ v₂ * ps₂.prod = 2 ^ m * (2 ^ d₂ * ps₂.prod) := by
    rw [← Nat.mul_assoc, ← pow_add, show m + d₂ = v₂ by omega]
  rw [hv1, hv2, Nat.gcd_mul_left]
  have hgcd_odd : Nat.gcd (2 ^ d₁ * ps₁.prod) (2 ^ d₂ * ps₂.prod) = Nat.gcd ps₁.prod ps₂.prod := by
    have hd_zero : d₁ = 0 ∨ d₂ = 0 := by omega
    rcases hd_zero with hd1 | hd2
    · rw [hd1, pow_zero, one_mul]
      have hcop : Nat.Coprime (2 ^ d₂) ps₁.prod :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (not_two_dvd_prod_of_isOddPrimeList h₁)).pow_left d₂
      rw [Nat.gcd_comm, hcop.gcd_mul_left_cancel ps₂.prod, Nat.gcd_comm]
    · rw [hd2, pow_zero, one_mul]
      have hcop : Nat.Coprime (2 ^ d₁) ps₂.prod :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (not_two_dvd_prod_of_isOddPrimeList h₂)).pow_left d₁
      exact hcop.gcd_mul_left_cancel ps₁.prod
  rw [hgcd_odd]
  have h2m_pos : 0 < 2 ^ m := pow_pos (by decide : 0 < 2) m
  have hg_pos : 0 < Nat.gcd ps₁.prod ps₂.prod :=
    Nat.gcd_pos_of_pos_left _ (prod_pos_of_isOddPrimeList h₁)
  rw [omega_mul h2m_pos.ne' hg_pos.ne', omega_two_pow, omega_gcd_odd_lists ps₁ ps₂ h₁ h₂]

/-! ## Section 2: Factored enumeration of nonisolated vertices `I(2^K * q - 1, K)` -/

/-- All odd primes `< q`, in strictly increasing order (exact when `q ≤ D0`). -/
def oddPrimesLt (q : ℕ) : List ℕ :=
  (List.range q).filter (fun p => decide (3 ≤ p ∧ p % 2 = 1) && isPrimeFast p)

/-- Enumerate `(v, psRev.reverse)` for `v ≥ v0` with `val = 2^v * prod ≤ N` and
`(v + s ≥ K + 1 ∨ 2 * val ≤ N)`. -/
def enumTwos (N K s : ℕ) (psRev : List ℕ) : ℕ → ℕ → ℕ → List (ℕ × List ℕ)
  | 0, _, _ => []
  | fuel + 1, v, val =>
    if N < val then []
    else
      let rest := enumTwos N K s psRev fuel (v + 1) (2 * val)
      if K + 1 ≤ v + s || 2 * val ≤ N then (v, psRev.reverse) :: rest else rest

/-- Non-mutual structurally recursive list extension helper (100% kernel-reducible). -/
def extendWith (f : List ℕ → ℕ → List (ℕ × List ℕ)) (prod lim : ℕ) :
    List ℕ → List (ℕ × List ℕ)
  | [] => []
  | p :: rest =>
    if lim < prod * p then []
    else f (p :: rest) p ++ extendWith f prod lim rest

/-- Enumerate nonisolated `(v, ps)` extending `psRev` (of product `prod`, length `s`) by at most
`rem` odd primes drawn nondecreasingly from `avail`. Structurally recursive on `rem`. -/
def enumOdd (N K fuel2 : ℕ) : ℕ → List ℕ → ℕ → ℕ → List ℕ → List (ℕ × List ℕ)
  | 0, _, _, _, _ => []
  | rem + 1, avail, prod, s, psRev =>
    let v0 := K - s
    let here := enumTwos N K s psRev fuel2 v0 ((1 <<< v0) * prod)
    let lim := N >>> (K - s - 1)
    here ++ extendWith
      (fun avail' p => enumOdd N K fuel2 rem avail' (prod * p) (s + 1) (p :: psRev))
      prod lim avail

/-- Candidate factorizations for `graph (2^K * q - 1) K`. For prime `q ≤ D0` with
`2^K * q ≤ 3^K`, these cover every nonisolated vertex. -/
def enumNonIso (q K : ℕ) : List (ℕ × List ℕ) :=
  let N := (1 <<< K) * q - 1
  enumOdd N K (K + q + 2) K (oddPrimesLt q) 1 0 []

/-! ## Section 3: Completeness and validity of `enumNonIso` -/

private lemma oddPrimesLt_pairwise_lt (q : ℕ) : (oddPrimesLt q).Pairwise (· < ·) := by
  unfold oddPrimesLt
  exact (List.pairwise_lt_range).filter _

private lemma mem_oddPrimesLt_iff {q p : ℕ} (hq : q ≤ D0) :
    p ∈ oddPrimesLt q ↔ p < q ∧ p.Prime ∧ 3 ≤ p := by
  unfold oddPrimesLt
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hpq, ⟨h3, _⟩, hpr⟩
    exact ⟨hpq, (isPrimeFast_iff p (by omega)).mp hpr, h3⟩
  · rintro ⟨hpq, hpr, h3⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    exact ⟨hpq, ⟨h3, hodd⟩, (isPrimeFast_iff p (by omega)).mpr hpr⟩

private lemma enumTwos_mem {N K s : ℕ} {psRev : List ℕ} {fuel v0 prod v : ℕ}
    (hv_ge : v0 ≤ v) (hfuel : v - v0 < fuel)
    (hval_le : 2 ^ v * prod ≤ N)
    (hcond : K + 1 ≤ v + s ∨ 2 * (2 ^ v * prod) ≤ N) :
    (v, psRev.reverse) ∈ enumTwos N K s psRev fuel v0 (2 ^ v0 * prod) := by
  induction fuel generalizing v0 with
  | zero => omega
  | succ fuel ih =>
    unfold enumTwos
    have hv0_le_N : 2 ^ v0 * prod ≤ N :=
      le_trans (Nat.mul_le_mul_right prod (Nat.pow_le_pow_right (by decide : 0 < 2) hv_ge)) hval_le
    have hnotgt : ¬ N < 2 ^ v0 * prod := by omega
    simp only [hnotgt, ↓reduceIte]
    by_cases hveq : v = v0
    · subst hveq
      have hc : (decide (K + 1 ≤ v + s) || decide (2 * (2 ^ v * prod) ≤ N)) = true := by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hcond
      simp only [hc, ↓reduceIte]
      exact List.mem_cons_self
    · have hv_gt : v0 + 1 ≤ v := by omega
      have hmul : 2 * (2 ^ v0 * prod) = 2 ^ (v0 + 1) * prod := by rw [pow_succ']; ring
      have hrest := ih hv_gt (by omega)
      rw [hmul]
      split_ifs
      · exact List.mem_cons_of_mem _ hrest
      · exact hrest

private lemma mem_extendWith_of_mem {f : List ℕ → ℕ → List (ℕ × List ℕ)} {avail : List ℕ}
    {prod lim p : ℕ} {x : ℕ × List ℕ}
    (hsort : avail.Pairwise (· < ·)) (hp_mem : p ∈ avail) (hp_lim : prod * p ≤ lim)
    (hx : ∀ rest, (p :: rest).Pairwise (· < ·) →
      (∀ q, q ∈ avail → p ≤ q → q ∈ p :: rest) →
      x ∈ f (p :: rest) p) :
    x ∈ extendWith f prod lim avail := by
  induction avail with
  | nil => simp at hp_mem
  | cons a rest ih =>
    have hsort' := hsort
    rw [List.pairwise_cons] at hsort
    unfold extendWith
    rcases List.mem_cons.mp hp_mem with rfl | hp_rest
    · have hnot : ¬ lim < prod * p := by omega
      simp only [hnot, ↓reduceIte, List.mem_append]
      refine Or.inl (hx rest hsort' ?_)
      intro q hq _
      exact hq
    · have hap : a < p := hsort.1 p hp_rest
      have ha_lim : prod * a ≤ lim :=
        le_trans (Nat.mul_le_mul_left prod (le_of_lt hap)) hp_lim
      have hnot : ¬ lim < prod * a := by omega
      simp only [hnot, ↓reduceIte, List.mem_append]
      refine Or.inr (ih hsort.2 hp_rest ?_)
      intro r hr hall
      refine hx r hr ?_
      intro q hq hqp
      rcases List.mem_cons.mp hq with rfl | hqr
      · omega
      · exact hall q hqr hqp

private lemma two_pow_le_prod_of_ge_two {L : List ℕ} (hL : ∀ q ∈ L, 2 ≤ q) :
    2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hL q (by simp)) (ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)))

private lemma enumOdd_complete {N K fuel2 v : ℕ}
    (hfuel : v < fuel2) :
    ∀ (ps₂ : List ℕ) (ps₁ avail : List ℕ),
      avail.Pairwise (· < ·) →
      ps₂.Pairwise (· ≤ ·) →
      (∀ p ∈ ps₂, p ∈ avail ∧ 3 ≤ p) →
      ps₁.length + ps₂.length < K →
      K ≤ v + (ps₁.length + ps₂.length) →
      2 ^ v * (ps₁.prod * ps₂.prod) ≤ N →
      (K + 1 ≤ v + (ps₁.length + ps₂.length) ∨ 2 * (2 ^ v * (ps₁.prod * ps₂.prod)) ≤ N) →
      (v, ps₁ ++ ps₂) ∈
        enumOdd N K fuel2 (K - ps₁.length) avail ps₁.prod ps₁.length ps₁.reverse := by
  intro ps₂
  induction ps₂ with
  | nil =>
    intro ps₁ avail _ _ _ hlen hΩ hle hcond
    have hrem_eq : K - ps₁.length = (K - ps₁.length - 1) + 1 := by simp at hlen; omega
    rw [hrem_eq]
    unfold enumOdd
    rw [List.mem_append]
    left
    have h1 : (1 <<< (K - ps₁.length)) * ps₁.prod = 2 ^ (K - ps₁.length) * ps₁.prod := by
      rw [Nat.shiftLeft_eq, one_mul]
    rw [h1]
    simp only [List.append_nil, List.length_nil, List.prod_nil, mul_one, add_zero] at hΩ hle hcond ⊢
    rw [show (v, ps₁) = (v, ps₁.reverse.reverse) by simp]
    exact enumTwos_mem (by omega) (by omega) hle hcond
  | cons p ps₂' ih =>
    intro ps₁ avail havail hps₂ hmem hlen hΩ hle hcond
    have hrem_eq : K - ps₁.length = (K - (ps₁.length + 1)) + 1 := by
      simp only [List.length_cons] at hlen; omega
    rw [hrem_eq]
    unfold enumOdd
    rw [List.mem_append]
    right
    have hp_spec := hmem p (by simp)
    have hps₂_cons := List.pairwise_cons.mp hps₂
    have hlim : ps₁.prod * p ≤ N >>> (K - ps₁.length - 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) _)]
      have h2_le : 2 ^ ps₂'.length ≤ ps₂'.prod :=
        two_pow_le_prod_of_ge_two (fun q hq => by have := (hmem q (List.mem_cons_of_mem _ hq)).2; omega)
      have hexp : K - ps₁.length - 1 ≤ v + ps₂'.length := by
        simp only [List.length_cons] at hΩ; omega
      have hpow_le : 2 ^ (K - ps₁.length - 1) ≤ 2 ^ v * ps₂'.prod := by
        calc 2 ^ (K - ps₁.length - 1)
            ≤ 2 ^ (v + ps₂'.length) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
          _ = 2 ^ v * 2 ^ ps₂'.length := pow_add 2 v ps₂'.length
          _ ≤ 2 ^ v * ps₂'.prod := Nat.mul_le_mul_left _ h2_le
      calc ps₁.prod * p * 2 ^ (K - ps₁.length - 1)
          ≤ ps₁.prod * p * (2 ^ v * ps₂'.prod) := Nat.mul_le_mul_left _ hpow_le
        _ = 2 ^ v * (ps₁.prod * (p :: ps₂').prod) := by rw [List.prod_cons]; ring
        _ ≤ N := hle
    refine mem_extendWith_of_mem havail hp_spec.1 hlim ?_
    intro rest hrest_sort hrest_mem
    have hih := ih (ps₁ ++ [p]) (p :: rest) hrest_sort hps₂_cons.2
      (fun q hq => ⟨hrest_mem q (hmem q (List.mem_cons_of_mem _ hq)).1 (hps₂_cons.1 q hq),
        (hmem q (List.mem_cons_of_mem _ hq)).2⟩)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hΩ ⊢; omega)
      (by
        simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hle ⊢
        simpa [mul_assoc] using hle)
      (by
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hcond ⊢
        rcases hcond with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by simpa [mul_assoc] using h2))
    simpa [List.append_assoc, List.length_append, List.prod_append, List.reverse_append] using hih

/-- For prime `q ≤ D0` with `2^K * q ≤ 3^K`, every nonisolated vertex of
`graph (2^K * q - 1) K` appears in factored form in `enumNonIso q K`. -/
lemma mem_enumNonIso_of_noniso {q K : ℕ} (hqD0 : q ≤ D0) (hq : q.Prime)
    (hscale : 2 ^ K * q ≤ 3 ^ K) {x : Fin (2 ^ K * q - 1)}
    (hnoniso : ∃ y, (graph (2 ^ K * q - 1) K).Adj x y) :
    ∃ v ps, x.val + 1 = 2 ^ v * ps.prod ∧ IsOddPrimeList ps ∧ (v, ps) ∈ enumNonIso q K := by
  let N := 2 ^ K * q - 1
  have h2K_pos : 0 < 2 ^ K := pow_pos (by decide : 0 < 2) K
  have hN_lt : N < 2 ^ K * q := by
    have : 1 ≤ 2 ^ K * q := Nat.mul_pos h2K_pos hq.pos
    dsimp only [N]; omega
  let m := x.val + 1
  have hm_pos : 0 < m := Nat.succ_pos x.val
  have hm_le : m ≤ N := x.isLt
  rcases hnoniso with ⟨y, hadj⟩
  have hΩ_m : K ≤ m.primeFactorsList.length := by
    rw [← hadj.2]
    exact omega_dvd_le (Nat.gcd_dvd_left _ _) hm_pos.ne'
  have hcond_m : K + 1 ≤ m.primeFactorsList.length ∨ 2 * m ≤ N := by
    by_cases hgt : K + 1 ≤ m.primeFactorsList.length
    · exact Or.inl hgt
    · right
      have hΩ_eq : m.primeFactorsList.length = K := by omega
      have hgm : Nat.gcd m (y.val + 1) = m :=
        eq_of_dvd_of_omega_eq (Nat.gcd_dvd_left _ _) hm_pos.ne' (by rw [hadj.2, hΩ_eq])
      have hdvd : m ∣ y.val + 1 := hgm ▸ Nat.gcd_dvd_right m (y.val + 1)
      rcases hdvd with ⟨c, hc⟩
      have hc_ne0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
      have hc_ne1 : c ≠ 1 := by
        rintro rfl; rw [mul_one] at hc
        exact hadj.1 (Fin.ext (by dsimp only [m] at hc; omega))
      have hc2 : 2 ≤ c := by omega
      have h2m : 2 * m ≤ y.val + 1 := by rw [hc]; nlinarith
      have hy_le : y.val + 1 ≤ N := y.isLt
      omega
  rcases factor_two_pow_odd hm_pos with ⟨v, u, hmu, hodd_u, hu_pos⟩
  let ps := u.primeFactorsList
  have hps_odd : IsOddPrimeList ps := isOddPrimeList_primeFactorsList_odd hodd_u
  have hps_prod : ps.prod = u := Nat.prod_primeFactorsList hu_pos.ne'
  have hΩ_eq : m.primeFactorsList.length = v + ps.length := by
    rw [hmu, omega_mul (pow_pos (by decide : 0 < 2) v).ne' hu_pos.ne', omega_two_pow]
  -- Every odd prime factor p ∈ ps satisfies p < q
  have hps_lt_q : ∀ p ∈ ps, p < q := by
    intro p hp
    have hpr := (hps_odd.2 p hp).1
    have hdvd : p ∣ u := Nat.dvd_of_mem_primeFactorsList hp
    rcases hdvd with ⟨u', hu'⟩
    have hu'_pos : 0 < u' := Nat.pos_of_mul_pos_left (hu' ▸ hu_pos)
    have hodd_u' : ¬ 2 ∣ u' := fun h => hodd_u (hu' ▸ dvd_mul_of_dvd_right h p)
    have hu'_om : u'.primeFactorsList.length + 1 = ps.length := by
      have := omega_mul hpr.ne_zero hu'_pos.ne'
      rw [← hu', omega_prime hpr] at this
      dsimp only [ps]; omega
    have hu'_ge : 2 ^ u'.primeFactorsList.length ≤ u' := two_pow_factors_le u' hu'_pos
    rcases hcond_m with hbig | h2m
    · have hexp : K ≤ v + u'.primeFactorsList.length := by omega
      have hle : 2 ^ K * p ≤ m := by
        calc 2 ^ K * p
            ≤ 2 ^ (v + u'.primeFactorsList.length) * p :=
              Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
          _ = 2 ^ v * (p * 2 ^ u'.primeFactorsList.length) := by rw [pow_add]; ring
          _ ≤ 2 ^ v * (p * u') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p hu'_ge)
          _ = m := by rw [← hu', ← hmu]
      have hlt : 2 ^ K * p < 2 ^ K * q := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt
    · have hexp : K ≤ v + 1 + u'.primeFactorsList.length := by omega
      have hle : 2 ^ K * p ≤ 2 * m := by
        calc 2 ^ K * p
            ≤ 2 ^ (v + 1 + u'.primeFactorsList.length) * p :=
              Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
          _ = 2 * (2 ^ v * (p * 2 ^ u'.primeFactorsList.length)) := by rw [pow_add, pow_add, pow_one]; ring
          _ ≤ 2 * (2 ^ v * (p * u')) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left p hu'_ge))
          _ = 2 * m := by rw [← hu', ← hmu]
      have hlt : 2 ^ K * p < 2 ^ K * q := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt
  -- ps.length < K since 3 ^ ps.length ≤ u ≤ N < 3 ^ K
  have hps_len_lt : ps.length < K := by
    have h3u : 3 ^ ps.length ≤ u := three_pow_factors_le hu_pos hodd_u
    have hu_le : u ≤ N := by
      have : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
      nlinarith
    have hlt3 : 3 ^ ps.length < 3 ^ K := by omega
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show K ≤ ps.length by omega)
    omega
  -- v < K + q + 2 since 2^v ≤ m < 2^K * q < 2^(K + q)
  have hv_lt : v < K + q + 2 := by
    have h2v_le : 2 ^ v ≤ m := by nlinarith
    have hq_lt_pow : q < 2 ^ q := Nat.lt_two_pow_self
    have h2v_lt : 2 ^ v < 2 ^ (K + q) := by
      rw [pow_add]
      calc 2 ^ v ≤ m := h2v_le
        _ < 2 ^ K * q := by omega
        _ < 2 ^ K * 2 ^ q := Nat.mul_lt_mul_of_pos_left hq_lt_pow h2K_pos
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show K + q ≤ v by omega)
    omega
  refine ⟨v, ps, hps_prod ▸ hmu, hps_odd, ?_⟩
  unfold enumNonIso
  rw [Nat.shiftLeft_eq, one_mul]
  have hmem := enumOdd_complete (N := N) (K := K) (fuel2 := K + q + 2) (v := v) hv_lt ps []
    (oddPrimesLt q) (oddPrimesLt_pairwise_lt q) hps_odd.1
    (fun p hp => ⟨(mem_oddPrimesLt_iff hqD0).mpr ⟨hps_lt_q p hp, (hps_odd.2 p hp).1, (hps_odd.2 p hp).2⟩,
      (hps_odd.2 p hp).2⟩)
    (by simpa using hps_len_lt)
    (by simpa [hΩ_eq] using hΩ_m)
    (by simpa [hps_prod, ← hmu] using hm_le)
    (by simpa [hΩ_eq, hps_prod, ← hmu] using hcond_m)
  simpa using hmem

/-! ## Section 4: Checker and soundness -/

def natMin (a b : ℕ) : ℕ := if a ≤ b then a else b

lemma natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  unfold natMin; split_ifs <;> omega

def checkPair (K : ℕ) (u v : ℕ × List ℕ) : Bool :=
  (u.1 + u.2.length == K && v.1 + v.2.length == K) ||
  (natMin u.1 v.1 + commonCount u.2 v.2 != K)

lemma checkPair_symm (K : ℕ) (u v : ℕ × List ℕ) : checkPair K u v = checkPair K v u := by
  unfold checkPair
  rw [Bool.and_comm, natMin_eq_min, natMin_eq_min, min_comm u.1 v.1, commonCount_symm u.2 v.2]

def checkBucket (K : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | u :: rest => rest.all (checkPair K u) && checkBucket K rest

lemma checkBucket_sound {K : ℕ} {L : List (ℕ × List ℕ)} (h : checkBucket K L = true) :
    ∀ u ∈ L, ∀ v ∈ L, u ≠ v → checkPair K u v = true := by
  induction L with
  | nil => intro u hu; simp at hu
  | cons a rest ih =>
    unfold checkBucket at h
    rcases (Bool.and_eq_true _ _).mp h with ⟨hall, hrest⟩
    intro u hu v hv hne
    rcases List.mem_cons.mp hu with rfl | hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd rfl hne
      · exact List.all_eq_true.mp hall v hv'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · rw [checkPair_symm]; exact List.all_eq_true.mp hall u hu'
      · exact ih hrest u hu' v hv' hne

def checkBuckets (K pal : ℕ) (labeled : List ((ℕ × List ℕ) × ℕ)) : Bool :=
  (List.range pal).all (fun c =>
    checkBucket K ((labeled.filter (fun x => x.2 == c)).map (fun x => x.1)))

/-- Check a single plateau certificate `(q, K, cols)` plus no-prime gap `(pPrev, q)`. -/
def checkPlateauStep (pPrev q K : ℕ) (cols : List ℕ) : Bool :=
  decide (q ≤ D0 ∧ pPrev < q ∧ 2 ^ K * q ≤ 3 ^ K) &&
  isPrimeFast q &&
  ((List.range q).all (fun m => !(decide (pPrev < m) && isPrimeFast m))) &&
  let pal := piFast (q - 1) + 1
  let verts := enumNonIso q K
  cols.length == verts.length &&
  cols.all (fun c => c < pal) &&
  checkBuckets K pal (verts.zip cols)

/-- Soundness of `checkPlateauStep`: covers every `n, k` with `pPrev ≤ n / 2^k < q`. -/
theorem plateau_of_checkPlateauStep {pPrev q K : ℕ} {cols : List ℕ}
    (hchk : checkPlateauStep pPrev q K cols = true)
    (n k : ℕ) (hn : 1 ≤ n) (hlo : pPrev ≤ n / 2 ^ k) (hhi : n / 2 ^ k < q) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  unfold checkPlateauStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hqD0, hpPrev_lt, hscale⟩, hq_fast⟩, hno_prime⟩, ⟨hlen_eq, hcols_lt⟩, hbuckets⟩
  have hq_pr : q.Prime := (isPrimeFast_iff q hqD0).mp hq_fast
  have hpal_eq : piFast (q - 1) + 1 = Nat.primeCounting (q - 1) + 1 := by
    rw [piFast_eq_primeCounting (q - 1) (by omega)]
  set N := 2 ^ K * q - 1
  set pal := piFast (q - 1) + 1
  set verts := enumNonIso q K
  set labeled := verts.zip cols
  -- Build colouring of nonisolated vertices of `graph N K`
  have hcol_noniso :
      ((graph N K).induce {x | ∃ y, (graph N K).Adj x y}).Colorable
        (Nat.primeCounting (q - 1) + 1) := by
    classical
    have hex : ∀ x : {x : Fin N // ∃ y, (graph N K).Adj x y},
        ∃ v ps c, x.1.val + 1 = 2 ^ v * ps.prod ∧ IsOddPrimeList ps ∧
          ((v, ps), c) ∈ labeled ∧ c < Nat.primeCounting (q - 1) + 1 := by
      intro x
      obtain ⟨v, ps, hxval, hps_odd, hmem_v⟩ :=
        mem_enumNonIso_of_noniso hqD0 hq_pr hscale x.2
      obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hmem_v
      have hi_c : i < cols.length := by dsimp only [verts] at hlen_eq; omega
      have hzip_mem : (verts[i], cols[i]) ∈ labeled := by
        have hi_z : i < labeled.length := by
          dsimp only [labeled]; rw [List.length_zip]; omega
        have hget : labeled[i] = (verts[i], cols[i]) := by
          dsimp only [labeled]; exact List.getElem_zip
        rw [← hget]
        exact List.getElem_mem hi_z
      rw [hvi] at hzip_mem
      have hc_lt : cols[i] < pal :=
        List.all_eq_true.mp hcols_lt cols[i] (List.getElem_mem hi_c) |> of_decide_eq_true
      exact ⟨v, ps, cols[i], hxval, hps_odd, hzip_mem, hpal_eq ▸ hc_lt⟩
    let f : {x : Fin N // ∃ y, (graph N K).Adj x y} → Fin (Nat.primeCounting (q - 1) + 1) :=
      fun x => ⟨(hex x).choose_spec.choose_spec.choose,
        (hex x).choose_spec.choose_spec.choose_spec.2.2.2⟩
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro x y hadj heq_fin
    have hadj' : (graph N K).Adj x.1 y.1 := hadj
    have heq_c : (hex x).choose_spec.choose_spec.choose =
        (hex y).choose_spec.choose_spec.choose := congrArg Fin.val heq_fin
    let vx := (hex x).choose
    let psx := (hex x).choose_spec.choose
    let cx := (hex x).choose_spec.choose_spec.choose
    have hx_sp : x.1.val + 1 = 2 ^ vx * psx.prod ∧ IsOddPrimeList psx ∧
        ((vx, psx), cx) ∈ labeled ∧ cx < Nat.primeCounting (q - 1) + 1 :=
      (hex x).choose_spec.choose_spec.choose_spec
    let vy := (hex y).choose
    let psy := (hex y).choose_spec.choose
    let cy := (hex y).choose_spec.choose_spec.choose
    have hy_sp : y.1.val + 1 = 2 ^ vy * psy.prod ∧ IsOddPrimeList psy ∧
        ((vy, psy), cy) ∈ labeled ∧ cy < Nat.primeCounting (q - 1) + 1 :=
      (hex y).choose_spec.choose_spec.choose_spec
    have hcx_lt : cx < pal := hpal_eq.symm ▸ hx_sp.2.2.2
    have hcb : checkBucket K ((labeled.filter (fun z => z.2 == cx)).map (fun z => z.1)) = true :=
      List.all_eq_true.mp hbuckets cx (List.mem_range.mpr hcx_lt)
    have hux_mem : (vx, psx) ∈ (labeled.filter (fun z => z.2 == cx)).map (fun z => z.1) := by
      exact List.mem_map.mpr ⟨((vx, psx), cx), List.mem_filter.mpr ⟨hx_sp.2.2.1, beq_self_eq_true cx⟩, rfl⟩
    have huy_mem : (vy, psy) ∈ (labeled.filter (fun z => z.2 == cx)).map (fun z => z.1) := by
      exact List.mem_map.mpr ⟨((vy, psy), cy),
        List.mem_filter.mpr ⟨hy_sp.2.2.1, beq_iff_eq.mpr heq_c.symm⟩, rfl⟩
    have hne_u : (vx, psx) ≠ (vy, psy) := by
      intro h
      injection h with hv hps
      have hxval : x.1.val + 1 = y.1.val + 1 := by
        rw [hx_sp.1, hy_sp.1, hv, hps]
      exact hadj'.1 (Fin.ext (by omega))
    have hpair := checkBucket_sound hcb (vx, psx) hux_mem (vy, psy) huy_mem hne_u
    unfold checkPair at hpair
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpair
    rcases hpair with ⟨hKx, hKy⟩ | hneK
    · -- Both have Ω = K: contradicts adjacency (Lemma 4.1)
      have hΩx : (x.1.val + 1).primeFactorsList.length = K := by
        have hpx : psx.prod.primeFactorsList.length = psx.length := by
          have hperm := Nat.primeFactorsList_unique (l := psx) rfl (fun p hp => (hx_sp.2.1.2 p hp).1)
          rw [← hperm.length_eq]
        rw [hx_sp.1, omega_mul (pow_pos (by decide : 0 < 2) vx).ne'
          (prod_pos_of_isOddPrimeList hx_sp.2.1).ne', omega_two_pow, hpx, hKx]
      have hΩy : (y.1.val + 1).primeFactorsList.length = K := by
        have hpy : psy.prod.primeFactorsList.length = psy.length := by
          have hperm := Nat.primeFactorsList_unique (l := psy) rfl (fun p hp => (hy_sp.2.1.2 p hp).1)
          rw [← hperm.length_eq]
        rw [hy_sp.1, omega_mul (pow_pos (by decide : 0 < 2) vy).ne'
          (prod_pos_of_isOddPrimeList hy_sp.2.1).ne', omega_two_pow, hpy, hKy]
      have hgx : Nat.gcd (x.1.val + 1) (y.1.val + 1) = x.1.val + 1 :=
        eq_of_dvd_of_omega_eq (Nat.gcd_dvd_left _ _) (Nat.succ_ne_zero _) (by rw [hadj'.2, hΩx])
      have hgy : Nat.gcd (x.1.val + 1) (y.1.val + 1) = y.1.val + 1 :=
        eq_of_dvd_of_omega_eq (Nat.gcd_dvd_right _ _) (Nat.succ_ne_zero _) (by rw [hadj'.2, hΩy])
      exact hadj'.1 (Fin.ext (by have := hgx.symm.trans hgy; omega))
    · -- min vx vy + commonCount psx psy ≠ K: contradicts Ω(gcd) = K
      rw [natMin_eq_min] at hneK
      have hgcd_om : (Nat.gcd (x.1.val + 1) (y.1.val + 1)).primeFactorsList.length =
          min vx vy + commonCount psx psy := by
        rw [hx_sp.1, hy_sp.1]
        exact omega_gcd_factored hx_sp.2.1 hy_sp.2.1
      have h2 := hadj'.2
      omega
  -- Apply `plateau_scaling` (Lemma 3.2)
  have hlt_n : n < 2 ^ k * q := by
    have h2k_pos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have := (Nat.div_lt_iff_lt_mul h2k_pos).mp hhi
    rwa [Nat.mul_comm] at this
  have hchi := plateau_scaling q K hq_pr hscale hcol_noniso n k hn hlt_n
  -- Identify π(q - 1) = π(n / 2^k) since no prime lies in (pPrev, q)
  have hpi_eq : Nat.primeCounting (n / 2 ^ k) = Nat.primeCounting (q - 1) := by
    apply primeCounting_eq_of_no_prime_between (by omega)
    intro p hp1 hp2 hpr
    have hm := List.all_eq_true.mp hno_prime p (List.mem_range.mpr (by omega))
    have hpf : isPrimeFast p = true := (isPrimeFast_iff p (by omega)).mpr hpr
    have hgt : decide (pPrev < p) = true := decide_eq_true (by omega)
    rw [hgt, hpf] at hm
    simp at hm
  rwa [hpi_eq]

end GcdOmegaGraphChromaticNumber.Plateaus

