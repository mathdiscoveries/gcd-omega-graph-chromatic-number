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
# Section 6: Nested-rank check NC (regime `211 ≤ n / 2^k ≤ 8192`)

The nested-rank checker `checkNC X Y` (Lemmas 6.1–6.2) first tests
`2 ≤ X ≤ Y ≤ 32768`, then checks the light-rank and Hall inequalities.
If `checkNC X Y = true`, `nc_interval_upper` gives the chromatic upper
bound for `X ≤ n / 2^k ≤ Y` with the ratio taken in ℚ.
`NestedCerts` certifies 18 consecutive intervals covering `[211, 8192]`, proving
`nc_211_8192`:

  `211 ≤ n / 2^k → n / 2^k ≤ 8192 → (graph n k).chromaticNumber ≤ π(n / 2^k) + 1`.

This is regime 3 of the five-regime assembly in `GcdOmegaGraphChromaticNumber.Basic`;
the histogram check HC (`HistCerts.hc_8192_2pow48`) takes over from `8192`.

All decision procedures are 100% structurally recursive (zero `Acc.rec`, zero `native_decide`).

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.NestedCheck

open GcdOmegaGraphChromaticNumber.PrimeSieve

/-! ## Section 1: Kernel-reducible `natMin`, `natMax`, and `isqrtSmall` -/

def natMin (a b : ℕ) : ℕ := if a ≤ b then a else b
def natMax (a b : ℕ) : ℕ := if a ≤ b then b else a

lemma natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  unfold natMin; split_ifs <;> omega

lemma natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; split_ifs <;> omega

/-- Structurally recursive binary search for `⌊√n⌋` on `[lo, hi)`. -/
def isqrtBin : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtBin fuel n mid hi
      else isqrtBin fuel n lo mid

private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Exact `Nat.sqrt n` for all `n < 262144` (100% kernel-reducible). -/
def isqrtSmall (n : ℕ) : ℕ := isqrtBin 10 n 0 512

private lemma isqrtBin_spec : ∀ (fuel n lo hi : ℕ),
    lo * lo ≤ n → n < hi * hi → hi - lo ≤ 2 ^ fuel →
    let r := isqrtBin fuel n lo hi
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n lo hi hlo hhi hgap
    simp only [pow_zero] at hgap
    have hhi_le : hi ≤ lo + 1 := by omega
    have hsq : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul hhi_le hhi_le
    exact ⟨hlo, lt_of_lt_of_le hhi hsq⟩
  | succ fuel ih =>
    intro n lo hi hlo hhi hgap
    unfold isqrtBin
    by_cases hdone : hi ≤ lo + 1
    · simp only [hdone, ↓reduceIte]
      have hsq : hi * hi ≤ (lo + 1) * (lo + 1) := Nat.mul_le_mul hdone hdone
      exact ⟨hlo, lt_of_lt_of_le hhi hsq⟩
    · simp only [hdone, ↓reduceIte]
      by_cases hmid : (lo + hi) / 2 * ((lo + hi) / 2) ≤ n
      · simp only [hmid, ↓reduceIte]
        apply ih n ((lo + hi) / 2) hi hmid hhi
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      · simp only [hmid, ↓reduceIte]
        apply ih n lo ((lo + hi) / 2) hlo (by omega)
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega

lemma isqrtSmall_eq_sqrt {n : ℕ} (hn : n < 262144) : isqrtSmall n = Nat.sqrt n := by
  have h := isqrtBin_spec 10 n 0 512 (by omega) (by omega) (by decide)
  exact Nat.eq_sqrt.mpr h

/-! ## Section 2: Cut list `ncCuts` and bin assignment `binIdx` -/

def ncCuts : List (ℕ × ℕ) :=
  [(3, 2), (2, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1),
   (12, 1), (16, 1), (24, 1), (32, 1), (64, 1), (128, 1), (256, 1), (512, 1)]

def binIdxGo (prod pow2 : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | _, best, [] => best
  | idx, best, (cn, cd) :: rest =>
    if cn * pow2 ≤ prod * cd then binIdxGo prod pow2 (idx + 1) idx rest
    else binIdxGo prod pow2 (idx + 1) best rest

def binIdx (prod pow2 : ℕ) : ℕ := binIdxGo prod pow2 0 0 ncCuts

private lemma binIdxGo_spec (prod pow2 : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (idx best : ℕ),
      best < idx + L.length →
      (∀ (h : best < ncCuts.length),
        (ncCuts[best]).1 * pow2 ≤ prod * (ncCuts[best]).2) →
      (∀ (j : ℕ) (hj : j < L.length) (h2 : idx + j < ncCuts.length),
        L[j] = ncCuts[idx + j]) →
      idx + L.length ≤ ncCuts.length →
      let r := binIdxGo prod pow2 idx best L
      r < ncCuts.length ∧
        ∀ (hr : r < ncCuts.length), (ncCuts[r]).1 * pow2 ≤ prod * (ncCuts[r]).2 := by
  intro L
  induction L with
  | nil =>
    intro idx best hlt hbest _ hle
    simp only [List.length_nil, Nat.add_zero] at hlt hle
    unfold binIdxGo
    exact ⟨by omega, hbest⟩
  | cons c rest ih =>
    intro idx best hlt hbest hmatch hle
    rcases c with ⟨cn, cd⟩
    unfold binIdxGo
    have h0_eq : (cn, cd) = ncCuts[idx]'(by simp at hle; omega) := by
      have := hmatch 0 (by simp) (by simp at hle; omega)
      simpa using this
    have hmatch' : ∀ (j : ℕ) (hj : j < rest.length) (h2 : idx + 1 + j < ncCuts.length),
        rest[j] = ncCuts[idx + 1 + j] := by
      intro j hj h2
      have := hmatch (j + 1) (by simp; omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    split_ifs with hcond
    · apply ih (idx + 1) idx (by simp at hlt ⊢; omega)
      · intro _; rw [← h0_eq]; exact hcond
      · exact hmatch'
      · simp at hle; omega
    · apply ih (idx + 1) best (by simp at hlt ⊢; omega) hbest hmatch' (by simp at hle; omega)

lemma binIdx_spec {prod pow2 : ℕ} (h32 : 3 * pow2 ≤ prod * 2) :
    binIdx prod pow2 < ncCuts.length ∧
    ∀ (h : binIdx prod pow2 < ncCuts.length),
      (ncCuts[binIdx prod pow2]).1 * pow2 ≤ prod * (ncCuts[binIdx prod pow2]).2 := by
  unfold binIdx
  apply binIdxGo_spec prod pow2 ncCuts 0 0 (by decide)
  · intro _; simpa [ncCuts] using h32
  · intro j hj _; simp
  · simp

/-! ## Section 3: Structurally recursive enumeration of `𝒮(Y)` -/

/-- Node `(S, S.prod, 2^S.length, listMax S, listSigma S)` in `𝒮(Y)`. -/
abbrev NCNode := List ℕ × ℕ × ℕ × ℕ × ℕ

def ncOddPrimes (lim : ℕ) : List ℕ :=
  (List.range (lim + 1)).filter (fun p => decide (3 ≤ p ∧ p % 2 = 1) && isPrimeFast p)

private lemma ncOddPrimes_pairwise_lt (lim : ℕ) : (ncOddPrimes lim).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

private lemma mem_ncOddPrimes_iff {lim p : ℕ} (hlim : lim < D0) :
    p ∈ ncOddPrimes lim ↔ p ≤ lim ∧ p.Prime ∧ 3 ≤ p := by
  unfold ncOddPrimes
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hpl, ⟨h3, _⟩, hpr⟩
    exact ⟨by omega, (isPrimeFast_iff p (by omega)).mp hpr, h3⟩
  · rintro ⟨hpl, hpr, h3⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    exact ⟨by omega, ⟨h3, hodd⟩, (isPrimeFast_iff p (by omega)).mpr hpr⟩

/-- Non-mutual structurally recursive extension helper (100% kernel-reducible). -/
def ncExtend (f : List ℕ → ℕ → List NCNode) (lim prod : ℕ) : List ℕ → List NCNode
  | [] => []
  | p :: rest =>
    if lim < prod * (p * p) then []
    else f (p :: rest) p ++ ncExtend f lim prod rest

/-- Structurally recursive DFS enumerating all nonempty sequences `S ∈ 𝒮(Y)` of length `≤ rem`. -/
def ncEnumAux (Y : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → List NCNode
  | 0, _, _, _, _, _ => []
  | rem + 1, avail, sRev, prod, pow2, sig =>
    ncExtend
      (fun avail' p =>
        let sRev' := p :: sRev
        let prod' := prod * p
        let pow2' := pow2 * 2
        let sig' := sig + (piFast p - 1)
        (sRev'.reverse, prod', pow2', p, sig') ::
          ncEnumAux Y rem avail' sRev' prod' pow2' sig')
      (2 * Y * pow2) prod avail

/-- Full prefix enumeration `𝒮(Y)` for `Y ≤ 32768`. -/
def enumNC (Y : ℕ) : List NCNode :=
  ncEnumAux Y 25 (ncOddPrimes (isqrtSmall (2 * Y))) [] 1 1 0

private lemma mem_ncExtend_of_mem {f : List ℕ → ℕ → List NCNode} {avail : List ℕ}
    {lim prod p : ℕ} {x : NCNode}
    (hsort : avail.Pairwise (· < ·)) (hp_mem : p ∈ avail) (hp_lim : prod * (p * p) ≤ lim)
    (hx : ∀ rest, (p :: rest).Pairwise (· < ·) →
      (∀ q, q ∈ avail → p ≤ q → q ∈ p :: rest) →
      x ∈ f (p :: rest) p) :
    x ∈ ncExtend f lim prod avail := by
  induction avail with
  | nil => simp at hp_mem
  | cons a rest ih =>
    have hsort' := hsort
    rw [List.pairwise_cons] at hsort
    unfold ncExtend
    rcases List.mem_cons.mp hp_mem with rfl | hp_rest
    · have hnot : ¬ lim < prod * (p * p) := by omega
      simp only [hnot, ↓reduceIte, List.mem_append]
      exact Or.inl (hx rest hsort' (fun _ hq _ => hq))
    · have hap : a < p := hsort.1 p hp_rest
      have ha_lim : prod * (a * a) ≤ lim :=
        le_trans (Nat.mul_le_mul_left prod (Nat.mul_le_mul (le_of_lt hap) (le_of_lt hap))) hp_lim
      have hnot : ¬ lim < prod * (a * a) := by omega
      simp only [hnot, ↓reduceIte, List.mem_append]
      refine Or.inr (ih hsort.2 hp_rest ?_)
      intro r hr hall
      refine hx r hr ?_
      intro q hq hqp
      rcases List.mem_cons.mp hq with rfl | hqr
      · omega
      · exact hall q hqr hqp

private lemma listSigma_append_singleton (s : List ℕ) (p : ℕ) :
    listSigma (s ++ [p]) = listSigma s + iota p := by
  simp [listSigma]

private lemma listMax_append_singleton (s : List ℕ) (p : ℕ) :
    listMax (s ++ [p]) = p := by
  have hne : s ++ [p] ≠ [] := by simp
  rw [listMax_eq_getLast hne, List.getLast_append_singleton]

private lemma ncEnumAux_complete {Y : ℕ} (_hY : Y ≤ 32768) :
    ∀ (rem : ℕ) (s₂ s₁ avail : List ℕ),
      s₂ ≠ [] →
      s₂.length ≤ rem →
      avail.Pairwise (· < ·) →
      s₂.Pairwise (· ≤ ·) →
      (∀ p ∈ s₂, p ∈ avail ∧ p ≤ D0) →
      (∀ (u v : List ℕ) (q : ℕ), s₂ = u ++ q :: v →
        (s₁ ++ u).prod * (q * q) ≤ 2 * Y * 2 ^ (s₁ ++ u).length) →
      (s₁ ++ s₂, (s₁ ++ s₂).prod, 2 ^ (s₁ ++ s₂).length, listMax (s₁ ++ s₂),
        listSigma (s₁ ++ s₂)) ∈
        ncEnumAux Y rem avail s₁.reverse s₁.prod (2 ^ s₁.length) (listSigma s₁) := by
  intro rem
  induction rem with
  | zero => intro s₂ _ _ hne hlen; cases s₂ with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
  | succ rem ih =>
    intro s₂ s₁ avail hne hlen havail hs₂ hmem hcond
    cases s₂ with
    | nil => exact absurd rfl hne
    | cons p rest =>
      unfold ncEnumAux
      have hp_mem : p ∈ avail := (hmem p (by simp)).1
      have hp_D0 : p ≤ D0 := (hmem p (by simp)).2
      have hp_lim : s₁.prod * (p * p) ≤ 2 * Y * 2 ^ s₁.length := by
        have := hcond [] rest p rfl
        simpa using this
      apply mem_ncExtend_of_mem havail hp_mem hp_lim
      intro tail htail_sort htail_cov
      have hpi_p : piFast p - 1 = iota p := by
        unfold iota; rw [piFast_eq_primeCounting p hp_D0]
      have hrev : (p :: s₁.reverse).reverse = s₁ ++ [p] := by simp
      have hprod : s₁.prod * p = (s₁ ++ [p]).prod := by simp
      have hpow2 : 2 ^ s₁.length * 2 = 2 ^ (s₁ ++ [p]).length := by
        simp [pow_succ]
      have hsig : listSigma s₁ + (piFast p - 1) = listSigma (s₁ ++ [p]) := by
        rw [hpi_p, listSigma_append_singleton]
      cases rest with
      | nil =>
        refine List.mem_cons.mpr (Or.inl ?_)
        rw [hrev, hprod, hpow2, hsig, listMax_append_singleton]
      | cons q rest' =>
        refine List.mem_cons.mpr (Or.inr ?_)
        rw [hprod, hpow2, hsig]
        have hlen' : (q :: rest').length ≤ rem := by simp only [List.length_cons] at hlen ⊢; omega
        have hs₂_cons := List.pairwise_cons.mp hs₂
        have hmem' : ∀ r ∈ q :: rest', r ∈ p :: tail ∧ r ≤ D0 := by
          intro r hr
          have hr_orig := hmem r (List.mem_cons_of_mem p hr)
          exact ⟨htail_cov r hr_orig.1 (hs₂_cons.1 r hr), hr_orig.2⟩
        have hcond' : ∀ (u v : List ℕ) (r : ℕ), q :: rest' = u ++ r :: v →
            ((s₁ ++ [p]) ++ u).prod * (r * r) ≤ 2 * Y * 2 ^ ((s₁ ++ [p]) ++ u).length := by
          intro u v r huv
          have hdecomp : p :: q :: rest' = (p :: u) ++ r :: v := by simp [huv]
          have h := hcond (p :: u) v r hdecomp
          simpa [List.append_assoc] using h
        have hrec := ih (q :: rest') (s₁ ++ [p]) (p :: tail) (List.cons_ne_nil _ _) hlen'
          htail_sort hs₂_cons.2 hmem' hcond'
        have hrev_eq : (s₁ ++ [p]).reverse = p :: s₁.reverse := by simp
        rw [hrev_eq] at hrec
        simpa [List.append_assoc] using hrec

private lemma three_pow_le_prod_of_isOddPrimeList {L : List ℕ} (hL : IsOddPrimeList L) :
    3 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    have hp3 : 3 ≤ p := (hL.2 p (by simp)).2
    have hps : IsOddPrimeList ps :=
      ⟨(List.pairwise_cons.mp hL.1).2, fun q hq => hL.2 q (List.mem_cons_of_mem _ hq)⟩
    exact Nat.mul_le_mul hp3 (ih hps)

private lemma listW_eq_prod_div_pow2 (L : List ℕ) :
    listW L = (L.prod : ℚ) / (2 : ℚ) ^ L.length := rfl

private lemma listV_eq_prod_div_pow2 (L : List ℕ) :
    listV L = (L.dropLast.prod : ℚ) / (2 : ℚ) ^ L.dropLast.length :=
  listW_eq_prod_div_pow2 L.dropLast

private lemma light_max_le {R : ℚ} {Q : List ℕ} (hQL : IsLightQ R Q) :
    (listMax Q : ℚ) ≤ 2 * R / 3 := by
  rcases hQL with ⟨hodd, hlen2, hw_le⟩
  have hQne : Q ≠ [] := by intro h; simp [h] at hlen2
  have hdecomp := List.dropLast_append_getLast hQne
  set S := Q.dropLast
  set r := Q.getLast hQne
  have hSne : S ≠ [] := by
    have := congrArg List.length hdecomp; simp at this; intro h; simp [h] at this; omega
  have hSodd : IsOddPrimeList S := by
    refine ⟨?_, fun q hq => hodd.2 q (by rw [← hdecomp]; exact List.mem_append_left _ hq)⟩
    have hp := hodd.1; rw [← hdecomp] at hp; exact (List.pairwise_append.mp hp).1
  have hS3 : (3 : ℚ) / 2 ≤ (S.prod : ℚ) / (2 : ℚ) ^ S.length := by
    have h3S : 3 ^ S.length ≤ S.prod := three_pow_le_prod_of_isOddPrimeList hSodd
    have hlen1 : 1 ≤ S.length := List.length_pos_of_ne_nil hSne
    have hpow : 3 * 2 ^ S.length ≤ 3 ^ S.length * 2 := by
      have hsub : S.length = 1 + (S.length - 1) := by omega
      rw [hsub, pow_add, pow_add, pow_one, pow_one]
      have h23 : 2 ^ (S.length - 1) ≤ 3 ^ (S.length - 1) := Nat.pow_le_pow_left (by decide) _
      nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast le_trans hpow (Nat.mul_le_mul_right 2 h3S)
  have hW_eq : listW Q = (S.prod : ℚ) / (2 : ℚ) ^ S.length * ((r : ℚ) / 2) := by
    rw [listW_eq_prod_div_pow2, ← hdecomp]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.length_append, List.length_singleton, pow_succ, Nat.cast_mul]
    ring
  have hr_eq : r = listMax Q := (listMax_eq_getLast hQne).symm
  rw [← hr_eq]
  have hmul : (3 : ℚ) / 2 * ((r : ℚ) / 2) ≤ listW Q := by
    rw [hW_eq]; exact mul_le_mul_of_nonneg_right hS3 (by positivity)
  linarith

/-- Completeness of `enumNC Y`: any nonempty `IsOddPrimeList S` satisfying the prefix bound
`V(prefix) * q^2 ≤ 2 Y` belongs to `enumNC Y`. -/
lemma mem_enumNC_of_valid {Y : ℕ} (hY : Y ≤ 32768) {S : List ℕ}
    (hodd : IsOddPrimeList S) (hne : S ≠ [])
    (hcond : ∀ (u v : List ℕ) (q : ℕ), S = u ++ q :: v →
      u.prod * (q * q) ≤ 2 * Y * 2 ^ u.length) :
    (S, S.prod, 2 ^ S.length, listMax S, listSigma S) ∈ enumNC Y := by
  unfold enumNC
  -- Length bound: S.length ≤ 25
  have hlen25 : S.length ≤ 25 := by
    have hdrop := List.dropLast_append_getLast hne
    set u := S.dropLast
    set q := S.getLast hne
    have hu_odd : IsOddPrimeList u := by
      refine ⟨?_, fun r hr => hodd.2 r (by rw [← hdrop]; exact List.mem_append_left _ hr)⟩
      have hp := hodd.1; rw [← hdrop] at hp; exact (List.pairwise_append.mp hp).1
    have hq3 : 3 ≤ q := (hodd.2 q (by rw [← hdrop]; simp)).2
    have hbd := hcond u [] q hdrop.symm
    have h3u : 3 ^ u.length ≤ u.prod := three_pow_le_prod_of_isOddPrimeList hu_odd
    have h3q : 3 ^ (u.length + 2) ≤ 2 * Y * 2 ^ u.length := by
      have h1 : 3 ^ u.length * (3 * 3) ≤ u.prod * (q * q) :=
        Nat.mul_le_mul h3u (Nat.mul_le_mul hq3 hq3)
      have h2 : 3 ^ (u.length + 2) = 3 ^ u.length * (3 * 3) := by rw [pow_add]; ring
      omega
    have hu_len : u.length + 1 = S.length := by
      have := congrArg List.length hdrop; simp at this; omega
    by_contra hgt
    have hu25 : 25 ≤ u.length := by omega
    -- (3/2)^25 * 9 > 2 * 32768 = 65536
    have hpow : 3 ^ (u.length + 2) * 2 ^ 25 ≥ 3 ^ 27 * 2 ^ u.length := by
      have hsub : u.length = 25 + (u.length - 25) := by omega
      rw [hsub]
      have h32 : 2 ^ (u.length - 25) ≤ 3 ^ (u.length - 25) :=
        Nat.pow_le_pow_left (by decide) _
      have hl : 3 ^ (25 + (u.length - 25) + 2) * 2 ^ 25 =
          3 ^ 27 * 2 ^ 25 * 3 ^ (u.length - 25) := by
        rw [show 25 + (u.length - 25) + 2 = 27 + (u.length - 25) by omega, pow_add]; ring
      have hr : 3 ^ 27 * 2 ^ (25 + (u.length - 25)) =
          3 ^ 27 * 2 ^ 25 * 2 ^ (u.length - 25) := by rw [pow_add]; ring
      rw [hl, hr]
      exact Nat.mul_le_mul_left _ h32
    have hnum : 3 ^ 27 > 65536 * 2 ^ 25 := by decide
    have hmul : 2 * Y * 2 ^ u.length * 2 ^ 25 ≤ 65536 * 2 ^ 25 * 2 ^ u.length := by
      calc 2 * Y * 2 ^ u.length * 2 ^ 25
          = (2 * Y) * (2 ^ 25 * 2 ^ u.length) := by ring
        _ ≤ 65536 * (2 ^ 25 * 2 ^ u.length) := Nat.mul_le_mul_right _ (by omega)
        _ = 65536 * 2 ^ 25 * 2 ^ u.length := by ring
    have hlt : 65536 * 2 ^ 25 * 2 ^ u.length < 3 ^ 27 * 2 ^ u.length :=
      Nat.mul_lt_mul_of_pos_right hnum (pow_pos (by decide : 0 < 2) _)
    have hstep : 3 ^ (u.length + 2) * 2 ^ 25 ≤ 2 * Y * 2 ^ u.length * 2 ^ 25 :=
      Nat.mul_le_mul_right _ h3q
    omega
  have h2Y_lt : 2 * Y < 262144 := by omega
  have hsq_eq : isqrtSmall (2 * Y) = Nat.sqrt (2 * Y) := isqrtSmall_eq_sqrt h2Y_lt
  have hlim_lt : isqrtSmall (2 * Y) < D0 := by
    rw [hsq_eq]
    have : Nat.sqrt (2 * Y) ≤ 2 * Y := Nat.sqrt_le_self (2 * Y)
    unfold D0; omega
  have hmem : ∀ p ∈ S, p ∈ ncOddPrimes (isqrtSmall (2 * Y)) ∧ p ≤ D0 := by
    intro p hp
    rcases List.append_of_mem hp with ⟨u, v, huv⟩
    have hbd := hcond u v p huv
    have hu_odd : IsOddPrimeList u := by
      refine ⟨?_, fun r hr => hodd.2 r (by rw [huv]; exact List.mem_append_left _ hr)⟩
      have hp1 := hodd.1; rw [huv] at hp1; exact (List.pairwise_append.mp hp1).1
    have h2u : 2 ^ u.length ≤ u.prod :=
      le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _) (three_pow_le_prod_of_isOddPrimeList hu_odd)
    have hp2 : p * p ≤ 2 * Y := by
      have h1 : 2 ^ u.length * (p * p) ≤ 2 * Y * 2 ^ u.length :=
        le_trans (Nat.mul_le_mul_right _ h2u) hbd
      rw [Nat.mul_comm (2 ^ u.length)] at h1
      exact Nat.le_of_mul_le_mul_right h1 (pow_pos (by decide : 0 < 2) _)
    have hp_le_sq : p ≤ isqrtSmall (2 * Y) := by
      rw [hsq_eq]; exact Nat.le_sqrt.mpr hp2
    have hp_spec := hodd.2 p hp
    exact ⟨(mem_ncOddPrimes_iff hlim_lt).mpr ⟨hp_le_sq, hp_spec.1, hp_spec.2⟩, by omega⟩
  have hrec := ncEnumAux_complete hY 25 S [] (ncOddPrimes (isqrtSmall (2 * Y))) hne hlen25
    (ncOddPrimes_pairwise_lt _) hodd.1 hmem (by simpa using hcond)
  simpa [listSigma] using hrec

/-! ## Section 4: Pure-kernel NC checker `checkNC` and soundness (Lemmas 6.1–6.2) -/

/-- Precomputed summary `(piFast t, piFast lastP - 1, sig, binIdx prod pow2, hc)` per node. -/
abbrev NCSum := ℕ × ℕ × ℕ × ℕ × ℕ

def summarizeNode (Y : ℕ) (e : NCNode) : NCSum :=
  let (_, prod, pow2, lastP, sig) := e
  let t := (Y * pow2) / prod
  let f := piFast lastP - 1
  (piFast t, f, sig, binIdx prod pow2, piFast (isqrtSmall t) - f)

def lmaxAt (sums : List NCSum) (betaY piCi : ℕ) : ℕ :=
  sums.foldl (fun acc (piT, f, sig, _, _) =>
    let li := natMin piT piCi
    if f < li then natMax acc (betaY + sig + li - 1) else acc) betaY

def highAt (sums : List NCSum) (idx : ℕ) : ℕ :=
  sums.foldl (fun acc (_, _, _, b, hc) =>
    if b == idx then acc + hc else acc) 0

def ncCutAt (sums : List NCSum) (Y betaY piSqY : ℕ) (c : ℕ × ℕ) : ℕ :=
  let piCi := piFast ((Y * c.2) / c.1)
  let lm := lmaxAt sums betaY piCi
  natMax (natMax lm piCi) piSqY

def checkNC (X Y : ℕ) : Bool :=
  decide (2 ≤ X ∧ X ≤ Y ∧ Y ≤ 32768) &&
  let piSqY := piFast (isqrtSmall Y)
  let betaY := piSqY + 1
  let sums := (enumNC Y).map (summarizeNode Y)
  let lmax0 := lmaxAt sums betaY (piFast ((2 * Y) / 3))
  let cuts := ncCuts.map (ncCutAt sums Y betaY piSqY)
  let highs := (List.range ncCuts.length).map (highAt sums)
  let bx := piFast X
  decide (lmax0 ≤ bx) &&
  cuts.all (fun ci =>
    let sumHi := (cuts.zip highs).foldl (fun acc (cl, hl) =>
      if ci ≤ cl then acc + hl else acc) 0
    decide (ci ≤ bx ∧ sumHi ≤ bx - ci))

private lemma foldl_natMax_ge {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (init : ℕ),
      init ≤ L.foldl (fun acc e => natMax acc (f e)) init ∧
      ∀ e ∈ L, f e ≤ L.foldl (fun acc e => natMax acc (f e)) init := by
  intro L
  induction L with
  | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons]
    have h1 := ih (natMax init (f a))
    have hinit : init ≤ natMax init (f a) := by rw [natMax_eq_max]; exact le_max_left _ _
    have hfa : f a ≤ natMax init (f a) := by rw [natMax_eq_max]; exact le_max_right _ _
    refine ⟨le_trans hinit h1.1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact le_trans hfa h1.1
    · exact h1.2 e he'

private lemma le_lmaxAt_of_mem {sums : List NCSum} {betaY piCi : ℕ}
    {s : NCSum} (hs : s ∈ sums) :
    let (piT, f, sig, _, _) := s
    let li := natMin piT piCi
    f < li → betaY + sig + li - 1 ≤ lmaxAt sums betaY piCi := by
  intro hlt
  rcases s with ⟨piT, f, sig, b, hc⟩
  let g : NCSum → ℕ := fun (piT, f, sig, _, _) =>
    let li := natMin piT piCi
    if f < li then betaY + sig + li - 1 else 0
  have heq : lmaxAt sums betaY piCi = sums.foldl (fun acc x => natMax acc (g x)) betaY := by
    unfold lmaxAt
    have hfn : (fun acc (x : NCSum) =>
        match x with
        | (piT, f, sig, _, _) =>
          let li := natMin piT piCi
          if f < li then natMax acc (betaY + sig + li - 1) else acc) =
      (fun acc x => natMax acc (g x)) := by
      funext acc ⟨piTa, fa, siga, ba, hca⟩
      dsimp only [g]
      by_cases h : fa < natMin piTa piCi
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; unfold natMax; split_ifs <;> omega
    exact congrArg (fun f => List.foldl f betaY sums) hfn
  rw [heq]
  have h := (foldl_natMax_ge g sums betaY).2 (piT, f, sig, b, hc) hs
  simpa [g, hlt] using h

private lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (init : ℕ),
      L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  intro L
  induction L with
  | nil => intro init; simp
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a), Nat.add_assoc]

private lemma finset_sum_toFinset_le_list_sum {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (L : List α), ∑ x ∈ L.toFinset, f x ≤ (L.map f).sum := by
  intro L
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

private lemma highAt_eq_sum (nodes : List NCNode) (Y idx : ℕ) :
    highAt (nodes.map (summarizeNode Y)) idx =
      (nodes.map (fun (_, prod, pow2, lastP, _) =>
        if binIdx prod pow2 == idx then
          piFast (isqrtSmall ((Y * pow2) / prod)) - (piFast lastP - 1)
        else 0)).sum := by
  unfold highAt
  have h := foldl_add_eq_sum (fun (s : NCSum) =>
    let (_, _, _, b, hc) := s
    if b == idx then hc else 0) (nodes.map (summarizeNode Y)) 0
  simp only [Nat.zero_add] at h
  have hstep : ∀ (L : List NCSum) (init : ℕ),
      L.foldl (fun acc (_, _, _, b, hc) => if b == idx then acc + hc else acc) init =
      L.foldl (fun acc s => acc + let (_, _, _, b, hc) := s; if b == idx then hc else 0) init := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro init; rcases a with ⟨_, _, _, ba, hca⟩; simp only [List.foldl_cons]
      split_ifs <;> [exact ih _; (rw [Nat.add_zero]; exact ih _)]
  rw [hstep, h, List.map_map]
  rfl

/-- Soundness of `checkNC` (Lemmas 6.1 and 6.2): covers all `n, k` with `X ≤ n / 2^k ≤ Y`. -/
theorem nc_interval_upper {X Y : ℕ} (hchk : checkNC X Y = true)
    (n k : ℕ) (hlo : X ≤ n / 2 ^ k) (hhi : (n : ℚ) / (2 : ℚ) ^ k ≤ (Y : ℚ)) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  unfold checkNC at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hX2, hXY, hY32⟩, hLmax0, hall⟩
  set R : ℚ := (n : ℚ) / (2 : ℚ) ^ k
  set Rnat : ℕ := n / 2 ^ k
  set piSqY := piFast (isqrtSmall Y)
  set betaY := piSqY + 1
  set nodes := enumNC Y
  set sums := nodes.map (summarizeNode Y)
  set cuts := ncCuts.map (ncCutAt sums Y betaY piSqY)
  set highs := (List.range ncCuts.length).map (highAt sums)
  have h2k_pos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have hR2 : 2 * 2 ^ k ≤ n := by
    have h1 := Nat.div_mul_le_self n (2 ^ k)
    have h2 := Nat.mul_le_mul_right (2 ^ k) (le_trans hX2 hlo)
    exact le_trans h2 h1
  have hRnat_le_Y : Rnat ≤ Y := by
    have h1 : (Rnat : ℚ) ≤ R := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
      exact_mod_cast Nat.div_mul_le_self n (2 ^ k)
    exact_mod_cast le_trans h1 hhi
  have hY_D0 : Y ≤ D0 := by unfold D0; omega
  have hX_D0 : X ≤ D0 := by omega
  have hsqY_eq : isqrtSmall Y = Nat.sqrt Y := isqrtSmall_eq_sqrt (by omega)
  have hpiSqY_eq : piSqY = Nat.primeCounting (Nat.sqrt Y) := by
    dsimp only [piSqY]; rw [hsqY_eq, piFast_eq_primeCounting _ (le_trans (Nat.sqrt_le_self Y) hY_D0)]
  have hbx_eq : piFast X = Nat.primeCounting X := piFast_eq_primeCounting X hX_D0
  have hbx_le_B : piFast X ≤ Nat.primeCounting Rnat := by
    rw [hbx_eq]; exact Nat.monotone_primeCounting hlo
  have hbeta_le : Nat.primeCounting (Nat.sqrt Rnat) + 1 ≤ betaY := by
    dsimp only [betaY]; rw [hpiSqY_eq]
    have := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hRnat_le_Y)
    omega
  -- Lemma 6.1(b): every light list `Q` with `listMax Q ≤ ci` satisfies `β + σ(Q) ≤ lmaxAt sums betaY (piFast ci)`
  have hlight_bound : ∀ (ci : ℕ), ci ≤ Y →
      ∀ Q, IsLightQ R Q → listMax Q ≤ ci →
        Nat.primeCounting (Nat.sqrt Rnat) + 1 + listSigma Q ≤ lmaxAt sums betaY (piFast ci) := by
    intro ci hci_Y Q hQL hmax_le
    rcases hQL with ⟨hodd, hlen2, hw_le⟩
    have hQne : Q ≠ [] := by intro h; simp [h] at hlen2
    set S := Q.dropLast
    set r := Q.getLast hQne
    have hQeq : S ++ [r] = Q := List.dropLast_append_getLast hQne
    have hSne : S ≠ [] := by
      have := congrArg List.length hQeq; simp at this; intro h; simp [h] at this; omega
    have hSodd : IsOddPrimeList S := by
      refine ⟨?_, fun q hq => hodd.2 q (by rw [← hQeq]; exact List.mem_append_left _ hq)⟩
      have hp := hodd.1; rw [← hQeq] at hp; exact (List.pairwise_append.mp hp).1
    have hr_spec := hodd.2 r (by rw [← hQeq]; simp)
    have hS_le_r : ∀ q ∈ S, q ≤ r := by
      have hp := hodd.1; rw [← hQeq] at hp
      intro q hq; exact (List.pairwise_append.mp hp).2.2 q hq r (by simp)
    have hr_eq_max : r = listMax Q := (listMax_eq_getLast hQne).symm
    -- Show S satisfies the prefix condition of `enumNC Y`
    have hS_cond : ∀ (u v : List ℕ) (q : ℕ), S = u ++ q :: v →
        u.prod * (q * q) ≤ 2 * Y * 2 ^ u.length := by
      intro u v q huv
      have hQ_decomp : Q = u ++ q :: (v ++ [r]) := by rw [← hQeq, huv]; simp [List.append_assoc]
      have hW_ge : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((r : ℚ) / 2) ≤ listW Q := by
        rw [listW_eq_prod_div_pow2, hQ_decomp]
        have hv_odd : IsOddPrimeList v := by
          refine ⟨?_, fun p hp => hodd.2 p (by rw [hQ_decomp]; simp [hp])⟩
          have hp := hodd.1; rw [hQ_decomp] at hp
          have hp2 := (List.pairwise_append.mp hp).2.1
          have hp3 := (List.pairwise_cons.mp hp2).2
          exact (List.pairwise_append.mp hp3).1
        have hv_ge : (2 : ℚ) ^ v.length ≤ (v.prod : ℚ) := by
          exact_mod_cast le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
            (three_pow_le_prod_of_isOddPrimeList hv_odd)
        have hlen_eq : (u ++ q :: (v ++ [r])).length = u.length + v.length + 2 := by simp; omega
        have hprod_eq : (u ++ q :: (v ++ [r])).prod = u.prod * q * v.prod * r := by
          simp [List.prod_append]; ring
        rw [hlen_eq, hprod_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        have hpow_eq : (2 : ℚ) ^ (u.length + v.length + 2) = (2 : ℚ) ^ u.length * (2 : ℚ) ^ v.length * 4 := by
          rw [pow_add, pow_add]; ring
        rw [hpow_eq, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (0 : ℚ) ≤ (u.prod : ℚ) * (q : ℚ) * (r : ℚ) := by positivity
        have h2 : (u.prod : ℚ) * (q : ℚ) * (r : ℚ) * (2 : ℚ) ^ v.length ≤
            (u.prod : ℚ) * (q : ℚ) * (r : ℚ) * (v.prod : ℚ) :=
          mul_le_mul_of_nonneg_left hv_ge h1
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ u.length * 4)
        linarith
      have hqr : (q : ℚ) ≤ (r : ℚ) := by
        exact_mod_cast hS_le_r q (by rw [huv]; simp)
      have h2 : (u.prod : ℚ) * ((q : ℚ) * (q : ℚ)) ≤ 2 * (Y : ℚ) * (2 : ℚ) ^ u.length := by
        have hq_nn : (0 : ℚ) ≤ (q : ℚ) := by positivity
        have hu_nn : (0 : ℚ) ≤ (u.prod : ℚ) / (2 : ℚ) ^ u.length := by positivity
        have h3 : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((q : ℚ) / 2) ≤ (Y : ℚ) / 2 := by
          have : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((q : ℚ) / 2) ≤
              (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((r : ℚ) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqr (by norm_num)) (by positivity)
          linarith
        have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℚ) ≤ 4 * (2 : ℚ) ^ u.length)
        have hlhs : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((q : ℚ) / 2) *
            (4 * (2 : ℚ) ^ u.length) = (u.prod : ℚ) * ((q : ℚ) * (q : ℚ)) := by
          field_simp; ring
        have hrhs : (Y : ℚ) / 2 * (4 * (2 : ℚ) ^ u.length) = 2 * (Y : ℚ) * (2 : ℚ) ^ u.length := by ring
        linarith
      exact_mod_cast h2
    have hS_mem : (S, S.prod, 2 ^ S.length, listMax S, listSigma S) ∈ nodes :=
      mem_enumNC_of_valid hY32 hSodd hSne hS_cond
    -- Bound r ≤ t = (Y * 2^S.length) / S.prod
    have hr_le_t : r ≤ (Y * 2 ^ S.length) / S.prod := by
      have hS_prod_pos : 0 < S.prod := by
        have := three_pow_le_prod_of_isOddPrimeList hSodd
        exact lt_of_lt_of_le (pow_pos (by decide : 0 < 3) _) this
      rw [Nat.le_div_iff_mul_le hS_prod_pos]
      have hW_eq : listW Q = (S.prod : ℚ) / (2 : ℚ) ^ S.length * ((r : ℚ) / 2) := by
        rw [listW_eq_prod_div_pow2, ← hQeq]
        simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
          List.length_append, List.length_singleton, pow_succ, Nat.cast_mul]
        ring
      have h1 : (S.prod : ℚ) * (r : ℚ) ≤ (Y : ℚ) * (2 : ℚ) ^ S.length := by
        have hle : (S.prod : ℚ) / (2 : ℚ) ^ S.length * ((r : ℚ) / 2) ≤ (Y : ℚ) / 2 := by
          linarith [hW_eq, hw_le, hhi]
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ 2 * (2 : ℚ) ^ S.length)
        have hl : (S.prod : ℚ) / (2 : ℚ) ^ S.length * ((r : ℚ) / 2) * (2 * (2 : ℚ) ^ S.length) =
            (S.prod : ℚ) * (r : ℚ) := by field_simp
        have hr' : (Y : ℚ) / 2 * (2 * (2 : ℚ) ^ S.length) = (Y : ℚ) * (2 : ℚ) ^ S.length := by ring
        linarith
      exact_mod_cast (by linarith : (r : ℚ) * (S.prod : ℚ) ≤ (Y : ℚ) * (2 : ℚ) ^ S.length)
    have ht_le_Y : (Y * 2 ^ S.length) / S.prod ≤ Y := by
      have h2le : 2 ^ S.length ≤ S.prod := le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
        (three_pow_le_prod_of_isOddPrimeList hSodd)
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm S.prod Y]; exact Nat.mul_le_mul_left Y h2le)
    have hlast_le_r : listMax S ≤ r := hS_le_r (listMax S) (listMax_mem hSne)
    have hr_le_Y : r ≤ Y := le_trans (hr_eq_max ▸ hmax_le) hci_Y
    have hlast_le_D0 : listMax S ≤ D0 := le_trans (le_trans hlast_le_r hr_le_Y) hY_D0
    have hpi_t : piFast ((Y * 2 ^ S.length) / S.prod) =
        Nat.primeCounting ((Y * 2 ^ S.length) / S.prod) :=
      piFast_eq_primeCounting _ (le_trans ht_le_Y hY_D0)
    have hpi_ci : piFast ci = Nat.primeCounting ci :=
      piFast_eq_primeCounting _ (le_trans hci_Y hY_D0)
    have hpi_last : piFast (listMax S) = Nat.primeCounting (listMax S) :=
      piFast_eq_primeCounting _ hlast_le_D0
    have hr_pi_pos : 1 ≤ Nat.primeCounting r := by
      have : 2 ≤ r := by omega
      have := Nat.monotone_primeCounting this
      have h2 : Nat.primeCounting 2 = 1 := by decide
      omega
    have hpi_r_le_min : Nat.primeCounting r ≤
        natMin (piFast ((Y * 2 ^ S.length) / S.prod)) (piFast ci) := by
      rw [natMin_eq_min, hpi_t, hpi_ci]
      exact le_min (Nat.monotone_primeCounting hr_le_t) (Nat.monotone_primeCounting (hr_eq_max ▸ hmax_le))
    have hf_lt : piFast (listMax S) - 1 <
        natMin (piFast ((Y * 2 ^ S.length) / S.prod)) (piFast ci) := by
      rw [hpi_last]
      have h1 := Nat.monotone_primeCounting hlast_le_r
      omega
    have hS_sum : summarizeNode Y (S, S.prod, 2 ^ S.length, listMax S, listSigma S) ∈ sums :=
      List.mem_map.mpr ⟨_, hS_mem, rfl⟩
    have hlm := le_lmaxAt_of_mem (betaY := betaY) (piCi := piFast ci) hS_sum hf_lt
    have hsigQ : listSigma Q = listSigma S + (Nat.primeCounting r - 1) := by
      rw [← hQeq, listSigma_append_singleton]; rfl
    omega
  -- Define threshold T(Q) = cuts[binIdx S.prod (2^S.length)]
  let qBin : List ℕ → ℕ := fun Q => binIdx Q.dropLast.prod (2 ^ Q.dropLast.length)
  let T : List ℕ → ℕ := fun Q => cuts.getD (qBin Q) 0
  have hcuts_len : cuts.length = ncCuts.length := List.length_map _
  have hhighs_len : highs.length = ncCuts.length := by simp [highs]
  have hHeavy_prefix : ∀ Q, IsHeavyQ R Q →
      3 * 2 ^ Q.dropLast.length ≤ Q.dropLast.prod * 2 ∧
      (Q.dropLast, Q.dropLast.prod, 2 ^ Q.dropLast.length, listMax Q.dropLast,
        listSigma Q.dropLast) ∈ nodes := by
    intro Q hQH
    rcases hQH with ⟨hodd, hlen2, hVP2⟩
    have hQne : Q ≠ [] := by intro h; simp [h] at hlen2
    set S := Q.dropLast
    set P := Q.getLast hQne
    have hQeq : S ++ [P] = Q := List.dropLast_append_getLast hQne
    have hSne : S ≠ [] := by
      have := congrArg List.length hQeq; simp at this; intro h; simp [h] at this; omega
    have hSodd : IsOddPrimeList S := by
      refine ⟨?_, fun q hq => hodd.2 q (by rw [← hQeq]; exact List.mem_append_left _ hq)⟩
      have hp := hodd.1; rw [← hQeq] at hp; exact (List.pairwise_append.mp hp).1
    have hP_eq : P = listMax Q := (listMax_eq_getLast hQne).symm
    have hS_le_P : ∀ q ∈ S, q ≤ P := by
      have hp := hodd.1; rw [← hQeq] at hp
      intro q hq; exact (List.pairwise_append.mp hp).2.2 q hq P (by simp)
    have h32 : 3 * 2 ^ S.length ≤ S.prod * 2 := by
      have h3S : 3 ^ S.length ≤ S.prod := three_pow_le_prod_of_isOddPrimeList hSodd
      have hlen1 : 1 ≤ S.length := List.length_pos_of_ne_nil hSne
      have hpow : 3 * 2 ^ S.length ≤ 3 ^ S.length * 2 := by
        have hsub : S.length = 1 + (S.length - 1) := by omega
        rw [hsub, pow_add, pow_add, pow_one, pow_one]
        have h23 : 2 ^ (S.length - 1) ≤ 3 ^ (S.length - 1) := Nat.pow_le_pow_left (by decide) _
        nlinarith
      omega
    refine ⟨h32, mem_enumNC_of_valid hY32 hSodd hSne ?_⟩
    intro u v q huv
    -- listW u * (q/2) * P^2 ≤ listW S * P^2 = listV Q * P^2 ≤ R ≤ Y.
    have hV_ge : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) ≤ listV Q := by
      rw [listV_eq_prod_div_pow2]
      change (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) ≤ (S.prod : ℚ) / (2 : ℚ) ^ S.length
      rw [huv]
      have hv_odd : IsOddPrimeList v := by
        refine ⟨?_, fun p hp => hSodd.2 p (by rw [huv]; simp [hp])⟩
        have hp := hSodd.1; rw [huv] at hp
        exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).2
      have hv_ge : (2 : ℚ) ^ v.length ≤ (v.prod : ℚ) := by
        exact_mod_cast le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
          (three_pow_le_prod_of_isOddPrimeList hv_odd)
      have hlen_eq : (u ++ q :: v).length = u.length + v.length + 1 := by simp; omega
      have hprod_eq : (u ++ q :: v).prod = u.prod * q * v.prod := by simp [List.prod_append]; ring
      rw [hlen_eq, hprod_eq, Nat.cast_mul, Nat.cast_mul]
      have hpow_eq : (2 : ℚ) ^ (u.length + v.length + 1) = (2 : ℚ) ^ u.length * (2 : ℚ) ^ v.length * 2 := by
        rw [pow_add, pow_add]; ring
      rw [hpow_eq, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (0 : ℚ) ≤ (u.prod : ℚ) * (q : ℚ) := by positivity
      have h2 : (u.prod : ℚ) * (q : ℚ) * (2 : ℚ) ^ v.length ≤ (u.prod : ℚ) * (q : ℚ) * (v.prod : ℚ) :=
        mul_le_mul_of_nonneg_left hv_ge h1
      have hpos2 : (0 : ℚ) ≤ (2 : ℚ) ^ u.length * 2 := by positivity
      have h3 := mul_le_mul_of_nonneg_right h2 hpos2
      linarith
    have hqP : (q : ℚ) ≤ (P : ℚ) := by exact_mod_cast hS_le_P q (by rw [huv]; simp)
    have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hSodd.2 q (by rw [huv]; simp)).2
    have hstep : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((q : ℚ) * (q : ℚ)) ≤ (Y : ℚ) := by
      have h1 : (q : ℚ) * (q : ℚ) ≤ (P : ℚ) * (P : ℚ) := mul_le_mul hqP hqP (by positivity) (by positivity)
      have h2 : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((q : ℚ) * (q : ℚ)) ≤
          listV Q * ((P : ℚ) * (P : ℚ)) :=
        mul_le_mul hV_ge h1 (by positivity) (le_trans (by positivity) hV_ge)
      have h3 : listV Q * ((P : ℚ) * (P : ℚ)) ≤ R := by
        rw [hP_eq]; simpa [sq] using hVP2
      linarith
    have hstep2 : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) * (q : ℚ)) ≤ 2 * (Y : ℚ) := by
      have : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) * (q : ℚ)) ≤
          (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) / 2) * ((q : ℚ) * (q : ℚ)) * 2 := by
        have hnn : (0 : ℚ) ≤ (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) * (q : ℚ)) := by positivity
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hstep2 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ u.length)
    have hl : (u.prod : ℚ) / (2 : ℚ) ^ u.length * ((q : ℚ) * (q : ℚ)) * (2 : ℚ) ^ u.length =
        (u.prod : ℚ) * ((q : ℚ) * (q : ℚ)) := by field_simp
    exact_mod_cast (by linarith : (u.prod : ℚ) * ((q : ℚ) * (q : ℚ)) ≤ 2 * (Y : ℚ) * (2 : ℚ) ^ u.length)
  -- Apply `fourClass_upper_of_kfree`!
  apply fourClass_upper_of_kfree n k hR2 T
  · -- (1) Light upper bound
    intro Q hQL
    have hmax : listMax Q ≤ (2 * Y) / 3 := by
      have h1 : (listMax Q : ℚ) ≤ 2 * R / 3 := light_max_le hQL
      have h2 : (listMax Q : ℚ) ≤ 2 * (Y : ℚ) / 3 := by linarith
      have h3 : 3 * listMax Q ≤ 2 * Y := by exact_mod_cast (by linarith : 3 * (listMax Q : ℚ) ≤ 2 * (Y : ℚ))
      omega
    exact le_trans (hlight_bound ((2 * Y) / 3) (by omega) Q hQL hmax) (le_trans hLmax0 hbx_le_B)
  · -- (2) Heavy–light threshold dominance
    intro Q_H hQH Q_L hQL hmax_RV
    have h32 := (hHeavy_prefix Q_H hQH).1
    obtain ⟨hbi_lt, hbi_le⟩ := binIdx_spec h32
    set i := qBin Q_H
    set c := ncCuts[i]'hbi_lt
    have hc_pos : 0 < c.1 := by
      have : ∀ x ∈ ncCuts, 0 < x.1 := by decide
      exact this c (List.getElem_mem hbi_lt)
    have hc_ge : c.2 ≤ c.1 := by
      have : ∀ x ∈ ncCuts, x.2 ≤ x.1 := by decide
      exact this c (List.getElem_mem hbi_lt)
    have hRV_le : R / listV Q_H ≤ (Y : ℚ) * (c.2 : ℚ) / (c.1 : ℚ) := by
      have hV_eq := listV_eq_prod_div_pow2 Q_H
      have hS_pos : (0 : ℚ) < (Q_H.dropLast.prod : ℚ) := by
        have h1 : (0 : ℚ) < (3 : ℚ) * (2 : ℚ) ^ Q_H.dropLast.length := by positivity
        have h2 : (3 : ℚ) * (2 : ℚ) ^ Q_H.dropLast.length ≤ (Q_H.dropLast.prod : ℚ) * 2 := by
          exact_mod_cast h32
        linarith
      have hV_ge_c : (c.1 : ℚ) / (c.2 : ℚ) ≤ listV Q_H := by
        rw [hV_eq]
        have hc2_pos : (0 : ℚ) < (c.2 : ℚ) := by
          have : ∀ x ∈ ncCuts, 0 < x.2 := by decide
          exact_mod_cast this c (List.getElem_mem hbi_lt)
        rw [div_le_div_iff₀ hc2_pos (by positivity)]
        exact_mod_cast hbi_le hbi_lt
      have hV_pos : 0 < listV Q_H := lt_of_lt_of_le (by
        have hc2_pos : (0 : ℚ) < (c.2 : ℚ) := by
          have : ∀ x ∈ ncCuts, 0 < x.2 := by decide
          exact_mod_cast this c (List.getElem_mem hbi_lt)
        exact div_pos (by exact_mod_cast hc_pos) hc2_pos) hV_ge_c
      have hR_nn : 0 ≤ R := by positivity
      calc R / listV Q_H ≤ (Y : ℚ) / listV Q_H := div_le_div_of_nonneg_right hhi hV_pos.le
        _ ≤ (Y : ℚ) / ((c.1 : ℚ) / (c.2 : ℚ)) :=
          div_le_div_of_nonneg_left (by positivity) (by
            have hc2_pos : (0 : ℚ) < (c.2 : ℚ) := by
              have : ∀ x ∈ ncCuts, 0 < x.2 := by decide
              exact_mod_cast this c (List.getElem_mem hbi_lt)
            exact div_pos (by exact_mod_cast hc_pos) hc2_pos) hV_ge_c
        _ = (Y : ℚ) * (c.2 : ℚ) / (c.1 : ℚ) := by rw [div_div_eq_mul_div]
    have hmax_ci : listMax Q_L ≤ (Y * c.2) / c.1 := by
      have h1 : (listMax Q_L : ℚ) ≤ (Y : ℚ) * (c.2 : ℚ) / (c.1 : ℚ) := le_trans hmax_RV hRV_le
      have h2 : (listMax Q_L : ℚ) * (c.1 : ℚ) ≤ (Y : ℚ) * (c.2 : ℚ) :=
        (le_div_iff₀ (by exact_mod_cast hc_pos)).mp h1
      have h3 : listMax Q_L * c.1 ≤ Y * c.2 := by exact_mod_cast h2
      exact (Nat.le_div_iff_mul_le hc_pos).mpr h3
    have hci_Y : (Y * c.2) / c.1 ≤ Y :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm c.1 Y]; exact Nat.mul_le_mul_left Y hc_ge)
    have hT_eq : T Q_H = ncCutAt sums Y betaY piSqY c := by
      dsimp only [T, cuts]
      rw [getD_eq_getElem _ _ (by rw [List.length_map]; exact hbi_lt), List.getElem_map]
    rw [hT_eq]
    unfold ncCutAt
    rw [natMax_eq_max, natMax_eq_max]
    exact le_trans (hlight_bound ((Y * c.2) / c.1) hci_Y Q_L hQL hmax_ci)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · -- (3) Heavy–core prime bound
    intro Q_H hQH
    have h32 := (hHeavy_prefix Q_H hQH).1
    obtain ⟨hbi_lt, hbi_le⟩ := binIdx_spec h32
    set i := qBin Q_H
    set c := ncCuts[i]'hbi_lt
    have hc_pos : 0 < c.1 := by
      have : ∀ x ∈ ncCuts, 0 < x.1 := by decide
      exact this c (List.getElem_mem hbi_lt)
    have hc2_pos : 0 < c.2 := by
      have : ∀ x ∈ ncCuts, 0 < x.2 := by decide
      exact this c (List.getElem_mem hbi_lt)
    have hc_ge : c.2 ≤ c.1 := by
      have : ∀ x ∈ ncCuts, x.2 ≤ x.1 := by decide
      exact this c (List.getElem_mem hbi_lt)
    have hRV_le : R / listV Q_H ≤ (Y : ℚ) * (c.2 : ℚ) / (c.1 : ℚ) := by
      have hV_ge_c : (c.1 : ℚ) / (c.2 : ℚ) ≤ listV Q_H := by
        rw [listV_eq_prod_div_pow2, div_le_div_iff₀ (by exact_mod_cast hc2_pos) (by positivity)]
        exact_mod_cast hbi_le hbi_lt
      have hc_div_pos : (0 : ℚ) < (c.1 : ℚ) / (c.2 : ℚ) :=
        div_pos (by exact_mod_cast hc_pos) (by exact_mod_cast hc2_pos)
      calc R / listV Q_H ≤ (Y : ℚ) / listV Q_H := div_le_div_of_nonneg_right hhi (lt_of_lt_of_le hc_div_pos hV_ge_c).le
        _ ≤ (Y : ℚ) / ((c.1 : ℚ) / (c.2 : ℚ)) := div_le_div_of_nonneg_left (by positivity) hc_div_pos hV_ge_c
        _ = (Y : ℚ) * (c.2 : ℚ) / (c.1 : ℚ) := by rw [div_div_eq_mul_div]
    have hfl_le : Nat.floor (R / listV Q_H) ≤ (Y * c.2) / c.1 := by
      rw [Nat.le_div_iff_mul_le hc_pos]
      have h1 : (Nat.floor (R / listV Q_H) : ℚ) ≤ R / listV Q_H :=
        Nat.floor_le (div_nonneg (by positivity) (by
          have hV_ge_c : (c.1 : ℚ) / (c.2 : ℚ) ≤ listV Q_H := by
            rw [listV_eq_prod_div_pow2, div_le_div_iff₀ (by exact_mod_cast hc2_pos) (by positivity)]
            exact_mod_cast hbi_le hbi_lt
          exact le_trans (by positivity) hV_ge_c))
      have h2 : (Nat.floor (R / listV Q_H) : ℚ) * (c.1 : ℚ) ≤ (Y : ℚ) * (c.2 : ℚ) :=
        (le_div_iff₀ (by exact_mod_cast hc_pos)).mp (le_trans h1 hRV_le)
      exact_mod_cast h2
    have hci_Y : (Y * c.2) / c.1 ≤ Y :=
      Nat.div_le_of_le_mul (by rw [Nat.mul_comm c.1 Y]; exact Nat.mul_le_mul_left Y hc_ge)
    have hT_eq : T Q_H = ncCutAt sums Y betaY piSqY c := by
      dsimp only [T, cuts]
      rw [getD_eq_getElem _ _ (by rw [List.length_map]; exact hbi_lt), List.getElem_map]
    rw [hT_eq]
    unfold ncCutAt
    rw [natMax_eq_max, natMax_eq_max, piFast_eq_primeCounting _ (le_trans hci_Y hY_D0)]
    exact le_trans (Nat.monotone_primeCounting hfl_le)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  · -- (4) Heavy–composite bound
    intro Q_H hQH
    have h32 := (hHeavy_prefix Q_H hQH).1
    obtain ⟨hbi_lt, _⟩ := binIdx_spec h32
    set i := qBin Q_H
    set c := ncCuts[i]'hbi_lt
    have hT_eq : T Q_H = ncCutAt sums Y betaY piSqY c := by
      dsimp only [T, cuts]
      rw [getD_eq_getElem _ _ (by rw [List.length_map]; exact hbi_lt), List.getElem_map]
    rw [hT_eq]
    unfold ncCutAt
    rw [natMax_eq_max, hpiSqY_eq]
    exact le_trans (Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hRnat_le_Y)) (le_max_right _ _)
  · -- (5) Hall condition (Lemma 6.1(a) + Lemma 6.2)
    intro s hs Q₀ hQ₀
    have hQ₀_H := hs Q₀ hQ₀
    have h32_0 := (hHeavy_prefix Q₀ hQ₀_H).1
    obtain ⟨hi₀_lt, _⟩ := binIdx_spec h32_0
    set i₀ := qBin Q₀
    have hT0_mem : T Q₀ ∈ cuts := by
      dsimp only [T]
      rw [getD_eq_getElem _ _ (by rw [hcuts_len]; exact hi₀_lt)]
      exact List.getElem_mem _
    have hhall_i₀ := List.all_eq_true.mp hall (T Q₀) hT0_mem
    simp only [decide_eq_true_eq] at hhall_i₀
    -- Partition `s.filter (T Q₀ ≤ T Q)` by `l = qBin Q < ncCuts.length`
    have hcard_bin : ∀ l < ncCuts.length,
        (s.filter (fun Q => qBin Q = l)).card ≤ highAt sums l := by
      intro l hl
      classical
      -- Map each Q in this bin to its node e(Q) = (S, S.prod, 2^S.length, listMax S, listSigma S) ∈ nodes
      let toNode : List ℕ → NCNode := fun Q =>
        (Q.dropLast, Q.dropLast.prod, 2 ^ Q.dropLast.length, listMax Q.dropLast, listSigma Q.dropLast)
      let sl := s.filter (fun Q => qBin Q = l)
      have hmaps : ∀ Q ∈ sl, toNode Q ∈ nodes.toFinset := by
        intro Q hQ
        have hQH := hs Q (Finset.mem_filter.mp hQ).1
        exact List.mem_toFinset.mpr (hHeavy_prefix Q hQH).2
      have hfiber : ∀ e ∈ nodes.toFinset,
          (sl.filter (fun Q => toNode Q = e)).card ≤
            if binIdx e.2.1 e.2.2.1 == l then
              piFast (isqrtSmall ((Y * e.2.2.1) / e.2.1)) - (piFast e.2.2.2.1 - 1)
            else 0 := by
        intro e he
        rcases e with ⟨Se, pe, p2e, lpe, sige⟩
        by_cases hbin : binIdx pe p2e = l
        · simp only [beq_iff_eq.mpr hbin, ↓reduceIte]
          -- Map each Q in fiber injectively into `Finset.Ico (piFast lpe - 1) (piFast (isqrtSmall ((Y * p2e) / pe)))` via `iota (listMax Q)`
          let fib := sl.filter (fun Q => toNode Q = (Se, pe, p2e, lpe, sige))
          have hcard_le : fib.card ≤
              (Finset.Ico (piFast lpe - 1) (piFast (isqrtSmall ((Y * p2e) / pe)))).card := by
            apply Finset.card_le_card_of_injOn (fun Q => iota (listMax Q))
            · intro Q hQ
              have hQ_sl := (Finset.mem_filter.mp hQ).1
              have hQ_eq := (Finset.mem_filter.mp hQ).2
              have hQH := hs Q (Finset.mem_filter.mp hQ_sl).1
              rcases hQH with ⟨hodd, hlen2, hVP2⟩
              have hQne : Q ≠ [] := by intro h; simp [h] at hlen2
              have hQdecomp : Q.dropLast ++ [listMax Q] = Q := by
                rw [listMax_eq_getLast hQne]; exact List.dropLast_append_getLast hQne
              have hSne : Q.dropLast ≠ [] := by
                intro h; rw [h] at hQdecomp
                have := congrArg List.length hQdecomp; simp at this; omega
              dsimp only [toNode] at hQ_eq
              injection hQ_eq with hSe hrest
              injection hrest with hpe hrest2
              injection hrest2 with hp2e hrest3
              injection hrest3 with hlpe _
              subst hSe hpe hp2e hlpe
              set S := Q.dropLast
              set P := listMax Q
              have hP_spec := hodd.2 P (listMax_mem hQne)
              have hlast_le_P : listMax S ≤ P := by
                have hp := hodd.1; rw [← hQdecomp] at hp
                exact (List.pairwise_append.mp hp).2.2 (listMax S) (listMax_mem hSne) P (by simp)
              -- P^2 ≤ ⌊Y / listV Q⌋ = ⌊Y * 2^S.length / S.prod⌋ since S = Q.dropLast.
              have hS_prod_pos : 0 < S.prod := by
                have h32 : 3 * 2 ^ S.length ≤ S.prod * 2 := (hHeavy_prefix Q ⟨hodd, hlen2, hVP2⟩).1
                have : 0 < 3 * 2 ^ S.length := by positivity
                omega
              have hP2_le : P * P ≤ (Y * 2 ^ S.length) / S.prod := by
                rw [Nat.le_div_iff_mul_le hS_prod_pos]
                have h1 : (S.prod : ℚ) / (2 : ℚ) ^ S.length * ((P : ℚ) * (P : ℚ)) ≤ (Y : ℚ) := by
                  have hV := listV_eq_prod_div_pow2 Q
                  have hle : listV Q * (P : ℚ) ^ 2 ≤ (Y : ℚ) := le_trans hVP2 hhi
                  rw [hV, sq] at hle; exact hle
                have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ S.length)
                have hl : (S.prod : ℚ) / (2 : ℚ) ^ S.length * ((P : ℚ) * (P : ℚ)) * (2 : ℚ) ^ S.length =
                    (P : ℚ) * (P : ℚ) * (S.prod : ℚ) := by field_simp
                exact_mod_cast (by linarith : (P : ℚ) * (P : ℚ) * (S.prod : ℚ) ≤ (Y : ℚ) * (2 : ℚ) ^ S.length)
              have ht_le_Y : (Y * 2 ^ S.length) / S.prod ≤ Y := by
                have h32 : 3 * 2 ^ S.length ≤ S.prod * 2 := (hHeavy_prefix Q ⟨hodd, hlen2, hVP2⟩).1
                have h2le : 2 ^ S.length ≤ S.prod := by omega
                exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm S.prod Y]; exact Nat.mul_le_mul_left Y h2le)
              have hsq_eq : isqrtSmall ((Y * 2 ^ S.length) / S.prod) =
                  Nat.sqrt ((Y * 2 ^ S.length) / S.prod) := isqrtSmall_eq_sqrt (by omega)
              have hP_le_sq : P ≤ isqrtSmall ((Y * 2 ^ S.length) / S.prod) := by
                rw [hsq_eq]; exact Nat.le_sqrt.mpr hP2_le
              have hsq_D0 : isqrtSmall ((Y * 2 ^ S.length) / S.prod) ≤ D0 := by
                rw [hsq_eq]; exact le_trans (Nat.sqrt_le_self _) (le_trans ht_le_Y hY_D0)
              have hlpe_D0 : listMax S ≤ D0 := le_trans (le_trans hlast_le_P hP_le_sq) hsq_D0
              rw [Finset.mem_coe, Finset.mem_Ico,
                piFast_eq_primeCounting _ hlpe_D0, piFast_eq_primeCounting _ hsq_D0]
              have hP_pi_pos : 1 ≤ Nat.primeCounting P := by
                have := Nat.monotone_primeCounting hP_spec.1.two_le
                have h2 : Nat.primeCounting 2 = 1 := by decide
                omega
              have h1 := Nat.monotone_primeCounting hlast_le_P
              have h2 := Nat.monotone_primeCounting hP_le_sq
              unfold iota
              dsimp only [S, P] at h1 h2 hP_pi_pos ⊢
              omega
            · intro Q₁ hQ₁ Q₂ hQ₂ heq_i
              have hQ₁_sl := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ₁)).1
              have hQ₁_eq := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ₁)).2
              have hQ₂_sl := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ₂)).1
              have hQ₂_eq := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ₂)).2
              have hQ₁H := hs Q₁ (Finset.mem_filter.mp hQ₁_sl).1
              have hQ₂H := hs Q₂ (Finset.mem_filter.mp hQ₂_sl).1
              have hne1 : Q₁ ≠ [] := by intro h; have := hQ₁H.2.1; simp [h] at this
              have hne2 : Q₂ ≠ [] := by intro h; have := hQ₂H.2.1; simp [h] at this
              have hP1 := (hQ₁H.1.2 (listMax Q₁) (listMax_mem hne1)).1
              have hP2 := (hQ₂H.1.2 (listMax Q₂) (listMax_mem hne2)).1
              have hPeq : listMax Q₁ = listMax Q₂ := iota_inj_on_primes hP1 hP2 heq_i
              have hdeq : Q₁.dropLast = Q₂.dropLast := by
                have h12 := hQ₁_eq.trans hQ₂_eq.symm
                dsimp only [toNode] at h12
                injection h12
              have h1 : Q₁ = Q₁.dropLast ++ [listMax Q₁] := by
                rw [listMax_eq_getLast hne1]; exact (List.dropLast_append_getLast hne1).symm
              have h2 : Q₂ = Q₂.dropLast ++ [listMax Q₂] := by
                rw [listMax_eq_getLast hne2]; exact (List.dropLast_append_getLast hne2).symm
              rw [h1, h2, hdeq, hPeq]
          simpa [Nat.card_Ico] using hcard_le
        · simp only [beq_false_of_ne hbin, Bool.false_eq_true, ↓reduceIte]
          suffices sl.filter (fun Q => toNode Q = (Se, pe, p2e, lpe, sige)) = ∅ by simp [this]
          ext Q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hQsl hQeq
          have hQl := (Finset.mem_filter.mp hQsl).2
          dsimp only [toNode] at hQeq
          injection hQeq with _ hrest
          injection hrest with hpe hrest2
          injection hrest2 with hp2e _
          dsimp only [qBin] at hQl
          rw [hpe, hp2e] at hQl
          exact hbin hQl
      calc sl.card
          = ∑ e ∈ nodes.toFinset, (sl.filter (fun Q => toNode Q = e)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext Q; simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun hQ => ⟨toNode Q, hmaps Q hQ, hQ, rfl⟩, fun ⟨_, _, hQ, _⟩ => hQ⟩
            · intro e₁ _ e₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro Q h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ e ∈ nodes.toFinset,
              (if binIdx e.2.1 e.2.2.1 == l then
                piFast (isqrtSmall ((Y * e.2.2.1) / e.2.1)) - (piFast e.2.2.2.1 - 1)
              else 0) := Finset.sum_le_sum hfiber
        _ ≤ highAt sums l := by
            dsimp only [sums]
            rw [highAt_eq_sum]
            exact finset_sum_toFinset_le_list_sum _ nodes
    -- Sum `hcard_bin` over all bins `l` with `T Q₀ ≤ cuts[l]`
    have hsum_zip : (cuts.zip highs).foldl
        (fun acc (cl, hl) => if T Q₀ ≤ cl then acc + hl else acc) 0 =
        ∑ l ∈ (Finset.range ncCuts.length).filter (fun l => T Q₀ ≤ cuts.getD l 0),
          highAt sums l := by
      have hfold := foldl_add_eq_sum (fun p : ℕ × ℕ => if T Q₀ ≤ p.1 then p.2 else 0)
        (cuts.zip highs) 0
      have hfold_eq : (cuts.zip highs).foldl
          (fun acc (cl, hl) => if T Q₀ ≤ cl then acc + hl else acc) 0 =
          ((cuts.zip highs).map (fun p => if T Q₀ ≤ p.1 then p.2 else 0)).sum := by
        have hstep : ∀ (L : List (ℕ × ℕ)) (init : ℕ),
            L.foldl (fun acc (cl, hl) => if T Q₀ ≤ cl then acc + hl else acc) init =
            L.foldl (fun acc p => acc + if T Q₀ ≤ p.1 then p.2 else 0) init := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons p rest ih =>
            intro init; rcases p with ⟨cl, hl⟩; simp only [List.foldl_cons]
            split_ifs <;> [exact ih _; (rw [Nat.add_zero]; exact ih _)]
        rw [hstep, hfold, Nat.zero_add]
      rw [hfold_eq]
      have hzip_map : ((cuts.zip highs).map (fun p => if T Q₀ ≤ p.1 then p.2 else 0)) =
          (List.range ncCuts.length).map (fun l => if T Q₀ ≤ cuts.getD l 0 then highAt sums l else 0) := by
        apply List.ext_getElem
        · simp [hcuts_len, hhighs_len]
        · intro l h1 h2
          simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
          have hl : l < ncCuts.length := by simp [hcuts_len, hhighs_len] at h1; exact h1
          have hcl : cuts[l]'(by omega) = cuts.getD l 0 :=
            (getD_eq_getElem cuts 0 (by omega)).symm
          have hhl : highs[l]'(by omega) = highAt sums l := by
            dsimp only [highs]; simp
          rw [hcl, hhl]
      have hlist_range_sum : ∀ (m : ℕ) (f : ℕ → ℕ),
          ((List.range m).map f).sum = ∑ l ∈ Finset.range m, f l := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, Finset.sum_range_succ, ih]
      rw [hzip_map, hlist_range_sum, Finset.sum_filter]
    have hcard_tot : (s.filter (fun Q => T Q₀ ≤ T Q)).card ≤
        ∑ l ∈ (Finset.range ncCuts.length).filter (fun l => T Q₀ ≤ cuts.getD l 0),
          (s.filter (fun Q => qBin Q = l)).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro Q hQ
        simp only [Finset.mem_filter] at hQ
        have hQH := hs Q hQ.1
        have hlt := (binIdx_spec (hHeavy_prefix Q hQH).1).1
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
        exact ⟨qBin Q, ⟨hlt, hQ.2⟩, hQ.1, rfl⟩
      · intro l₁ _ l₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro Q h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_le : ∑ l ∈ (Finset.range ncCuts.length).filter (fun l => T Q₀ ≤ cuts.getD l 0),
          (s.filter (fun Q => qBin Q = l)).card ≤
        ∑ l ∈ (Finset.range ncCuts.length).filter (fun l => T Q₀ ≤ cuts.getD l 0),
          highAt sums l :=
      Finset.sum_le_sum (fun l hl => hcard_bin l (Finset.mem_range.mp (Finset.mem_filter.mp hl).1))
    rw [← hsum_zip] at hsum_le
    have hbx_sub : piFast X - T Q₀ ≤ Nat.primeCounting Rnat - T Q₀ := by omega
    exact le_trans hcard_tot (le_trans hsum_le (le_trans hhall_i₀.2 hbx_sub))

end GcdOmegaGraphChromaticNumber.NestedCheck
