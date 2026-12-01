/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.PrimeSieveData
public import GcdOmegaGraphChromaticNumber.Elementary
import Mathlib.Tactic.Linarith

/-!
# Fast pure-kernel prime counting up to D0 = 524,288 (2^19)

Computes the odd-number prime bitmask up to `524,288` using repeated-doubling GMP bitmask
sieving over the 127 odd primes `≤ 719`, certifies the precomputed depth-4 radix-8 prefix tree
`piTree` in one `decide +kernel` check, and exports `O(1)`-depth kernel-computable `piFast n`
together with the exact soundness theorem:

  `∀ n ≤ 524288, piFast n = Nat.primeCounting n`

Zero `sorry`, zero `native_decide`, strictly standard axioms.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.PrimeSieve

/-! ## Section 1: Repeated-doubling GMP bitmask sieve -/

def B : ℕ := 262144
def D0 : ℕ := 524288

def maskB : ℕ := (1 <<< B) - 1

/-- Repeatedly OR-shift `m` by `s, 2s, 4s, ...` masked to `mask`. -/
def repDouble (m s mask : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 =>
    let m' := (m ||| (m <<< s)) &&& mask
    repDouble m' (2 * s) mask t

/-- Bitmask of odd composite multiples `p * (p + 2*j) < 2*B` of an odd prime `p`. -/
def markMultiplesWith (mask p : ℕ) : ℕ :=
  let start := (p * p - 1) / 2
  repDouble ((1 <<< start) &&& mask) p mask 18

/-- Bitmask of odd non-primes `< 2*B` (bit 0 = 1 is marked initially). -/
def compMask : ℕ :=
  let mask := maskB
  smallOddPrimes.foldl (fun acc p => acc ||| markMultiplesWith mask p) 1

/-- Bitmask of odd primes `< 2*B`: bit `k` is set iff `k < B` and `(2*k + 1).Prime`. -/
def primeMask : ℕ := maskB ^^^ compMask

/-! ## Section 2: Bitwise sieve soundness -/

private lemma testBit_mask (w k : ℕ) : ((1 <<< w) - 1).testBit k = decide (k < w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_maskB (k : ℕ) : maskB.testBit k = decide (k < B) :=
  testBit_mask B k

private lemma testBit_repDouble (start p : ℕ) :
    ∀ (t M m : ℕ),
      (∀ k, m.testBit k = decide (k < B ∧ ∃ j < M, k = start + j * p)) →
      ∀ k, (repDouble m (M * p) maskB t).testBit k =
        decide (k < B ∧ ∃ j < M * 2 ^ t, k = start + j * p)
  | 0, M, m, hm, k => by
    simpa [repDouble] using hm k
  | t + 1, M, m, hm, k => by
    dsimp only [repDouble]
    have hstep : ∀ k', (((m ||| (m <<< (M * p))) &&& maskB).testBit k') =
        decide (k' < B ∧ ∃ j < 2 * M, k' = start + j * p) := by
      intro k'
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_maskB]
      rw [hm k']
      by_cases hkB : k' < B
      · simp only [hkB, decide_true, Bool.and_true, true_and]
        by_cases hs : M * p ≤ k'
        · rw [hm (k' - M * p)]
          simp only [hs, decide_true, Bool.true_and]
          have hsubB : k' - M * p < B := by omega
          simp only [hsubB, true_and]
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, hsub⟩)
            · exact ⟨j, by omega, rfl⟩
            · refine ⟨j + M, by omega, ?_⟩
              have hmul : (j + M) * p = j * p + M * p := Nat.add_mul j M p
              omega
          · rintro ⟨j, hj, rfl⟩
            by_cases hjM : j < M
            · exact Or.inl ⟨j, hjM, rfl⟩
            · refine Or.inr ⟨j - M, by omega, ?_⟩
              have hmul : (j - M) * p + M * p = j * p := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              omega
        · simp only [hs, decide_false, Bool.false_and, Bool.or_false]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
          · rintro ⟨j, hj, rfl⟩
            refine ⟨j, ?_, rfl⟩
            by_contra hge
            have : M * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
            omega
      · simp [hkB]
    have hmul2 : 2 * (M * p) = (2 * M) * p := by ring
    rw [hmul2]
    have hrec := testBit_repDouble start p t (2 * M) ((m ||| (m <<< (M * p))) &&& maskB) hstep k
    have hpow : 2 * M * 2 ^ t = M * 2 ^ (t + 1) := by ring
    rwa [hpow] at hrec

private lemma testBit_markMultiples (p k : ℕ) (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    (markMultiplesWith maskB p).testBit k =
      decide (k < B ∧ p * p ≤ 2 * k + 1 ∧ p ∣ (2 * k + 1)) := by
  unfold markMultiplesWith
  set start := (p * p - 1) / 2
  have hstart2 : 2 * start + 1 = p * p := by
    have hpp_odd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
    have hpp_pos : 1 ≤ p * p := by nlinarith
    omega
  have hinit : ∀ k' : ℕ, (((1 <<< start) &&& maskB).testBit k') =
      decide (k' < B ∧ ∃ j < (1 : ℕ), k' = start + j * p) := by
    intro k'
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, testBit_maskB]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hkB⟩; exact ⟨hkB, 0, by omega, by simp⟩
    · rintro ⟨hkB, j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp; omega
  have h1 := testBit_repDouble start p 18 1 ((1 <<< start) &&& maskB) hinit k
  rw [one_mul] at h1
  rw [h1, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hkB, j, _, rfl⟩
    refine ⟨hkB, ?_, ⟨p + 2 * j, ?_⟩⟩
    · nlinarith
    · have : 2 * (start + j * p) + 1 = (2 * start + 1) + 2 * j * p := by ring
      rw [this, hstart2]; ring
  · rintro ⟨hkB, hle, ⟨q, hq⟩⟩
    have hq_ge : p ≤ q := by nlinarith
    have hq_odd : q % 2 = 1 := by
      by_contra heven
      have hq2 : q % 2 = 0 := by omega
      have : (p * q) % 2 = 0 := by rw [Nat.mul_mod, hq2]; simp
      omega
    set j := (q - p) / 2
    have h2j : 2 * j = q - p := by omega
    have hk_eq : k = start + j * p := by
      have h2k : 2 * k + 1 = p * (p + 2 * j) := by
        rw [hq]; congr 1; omega
      have h2k' : 2 * k + 1 = 2 * (start + j * p) + 1 := by
        rw [h2k]; nlinarith
      omega
    have hj_lt : j < 2 ^ 18 := by
      have hB : B = 2 ^ 18 := by decide
      have : j * 3 ≤ j * p := Nat.mul_le_mul_left j hp3
      omega
    exact ⟨hkB, j, hj_lt, hk_eq⟩

/-! ## Section 3: Kernel verification of `smallOddPrimes` (all odd primes `≤ 726`) -/

private def hasDivLoop (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivLoop n (d + 1) fuel

private def isPrimeTrial (n : ℕ) : Bool :=
  if n < 2 then false else !hasDivLoop n 2 n

private lemma hasDivLoop_sound (n : ℕ) :
    ∀ fuel d, 2 ≤ d →
      (hasDivLoop n d fuel = true → ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n) ∧
      (hasDivLoop n d fuel = false → ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ k ∣ n)
  | 0, d, _ => by
    refine ⟨fun h => by simp [hasDivLoop] at h, fun _ k hk1 hk2 => by omega⟩
  | fuel + 1, d, hd => by
    constructor
    · intro h
      unfold hasDivLoop at h
      by_cases hgt : d * d > n
      · simp [hgt] at h
      · by_cases hmod : n % d = 0
        · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
        · have hmodb : (n % d == 0) = false := beq_false_of_ne hmod
          simp only [hgt, ↓reduceIte, hmodb, Bool.false_eq_true] at h
          obtain ⟨k, hk1, hk2, hk3⟩ := (hasDivLoop_sound n fuel (d + 1) (by omega)).1 h
          exact ⟨k, by omega, hk2, hk3⟩
    · intro h k hk1 hk2 hsq hdvd
      unfold hasDivLoop at h
      by_cases hgt : d * d > n
      · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
        omega
      · by_cases hmod : n % d = 0
        · have hmodb : (n % d == 0) = true := beq_iff_eq.mpr hmod
          simp [hgt, hmodb] at h
        · have hmodb : (n % d == 0) = false := beq_false_of_ne hmod
          simp only [hgt, ↓reduceIte, hmodb, Bool.false_eq_true] at h
          by_cases hkd : k = d
          · subst hkd
            exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · exact (hasDivLoop_sound n fuel (d + 1) (by omega)).2 h k (by omega) (by omega) hsq hdvd

private lemma isPrimeTrial_iff (n : ℕ) : isPrimeTrial n = true ↔ n.Prime := by
  unfold isPrimeTrial
  by_cases hn2 : n < 2
  · simp only [hn2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [hn2, ↓reduceIte, Bool.not_eq_true']
    constructor
    · intro hfalse
      have hno := (hasDivLoop_sound n n 2 le_rfl).2 hfalse
      by_contra hnotp
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnotp
      have hmf_lt : n.minFac < 2 + n := by
        have := Nat.minFac_le (by omega : 0 < n); omega
      exact hno n.minFac hmf_p.two_le hmf_lt hmf_sq (Nat.minFac_dvd n)
    · intro hp
      cases h : hasDivLoop n 2 n with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨k, hk2, hksq, hkdvd⟩ := (hasDivLoop_sound n n 2 le_rfl).1 h
        rcases hp.eq_one_or_self_of_dvd k hkdvd with h1 | hself
        · omega
        · rw [hself] at hksq; nlinarith

private def checkSmallOddPrimes : Bool :=
  smallOddPrimes.all (fun p => decide (3 ≤ p ∧ p % 2 = 1) && isPrimeTrial p) &&
  (List.range 727).all (fun p =>
    !(decide (3 ≤ p ∧ p % 2 = 1) && isPrimeTrial p) || smallOddPrimes.contains p)

private theorem checkSmallOddPrimes_true : checkSmallOddPrimes = true := by
  decide +kernel

private lemma mem_smallOddPrimes_spec {p : ℕ} (hp : p ∈ smallOddPrimes) :
    p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 := by
  have h := (Bool.and_eq_true _ _).mp checkSmallOddPrimes_true |>.1
  have hmem := (List.all_eq_true.mp h) p hp
  have h1 := (Bool.and_eq_true _ _).mp hmem
  have h2 := of_decide_eq_true h1.1
  exact ⟨(isPrimeTrial_iff p).mp h1.2, h2.1, h2.2⟩

private lemma odd_prime_le_726_mem {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hle : p ≤ 726) : p ∈ smallOddPrimes := by
  have h := (Bool.and_eq_true _ _).mp checkSmallOddPrimes_true |>.2
  have hmem := (List.all_eq_true.mp h) p (List.mem_range.mpr (by omega))
  have hcond : (decide (3 ≤ p ∧ p % 2 = 1) && isPrimeTrial p) = true := by
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨h3, hodd⟩, (isPrimeTrial_iff p).mpr hp⟩
  rw [hcond] at hmem
  simpa [List.contains_iff_mem] using hmem

private lemma testBit_foldl_or (mask : ℕ) (ps : List ℕ) (acc k : ℕ) :
    (ps.foldl (fun a p => a ||| markMultiplesWith mask p) acc).testBit k =
      (acc.testBit k || ps.any (fun p => (markMultiplesWith mask p).testBit k)) := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

/-- Exact characterization of every bit of `primeMask`. -/
theorem testBit_primeMask_iff (k : ℕ) :
    primeMask.testBit k = true ↔ k < B ∧ (2 * k + 1).Prime := by
  unfold primeMask compMask
  rw [Nat.testBit_xor, testBit_maskB, testBit_foldl_or]
  have h1_bit : (1 : ℕ).testBit k = decide (k = 0) := by
    cases k with
    | zero => decide
    | succ k => simp [Nat.testBit_succ]
  rw [h1_bit]
  by_cases hkB : k < B
  · simp only [hkB, decide_true, Bool.true_xor, true_and]
    rw [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
    constructor
    · rintro ⟨hk0, hnone⟩
      have hn3 : 3 ≤ 2 * k + 1 := by omega
      by_contra hnotp
      set n := 2 * k + 1
      set p := n.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_sq : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnotp
      have hp_odd : p % 2 = 1 := by
        by_contra heven
        have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := dvd_trans h2p hp_dvd
        omega
      have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
      have hp_le : p ≤ 726 := by
        have : n < 524288 := by unfold B at hkB; omega
        by_contra hgt
        have : 727 * 727 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hp_mem : p ∈ smallOddPrimes := odd_prime_le_726_mem hp_pr hp3 hp_odd hp_le
      have hmark := testBit_markMultiples p k hp3 hp_odd
      have htrue : (markMultiplesWith maskB p).testBit k = true := by
        rw [hmark]; exact decide_eq_true ⟨hkB, hp_sq, hp_dvd⟩
      exact hnone p hp_mem htrue
    · intro hpr
      refine ⟨?_, ?_⟩
      · rintro rfl; exact absurd hpr (by decide)
      · intro p hp_mem
        rcases mem_smallOddPrimes_spec hp_mem with ⟨hp_pr, hp3, hp_odd⟩
        rw [testBit_markMultiples p k hp3 hp_odd]
        simp only [decide_eq_true_eq, not_and]
        intro _ hsq hdvd
        rcases hpr.eq_one_or_self_of_dvd p hdvd with h1 | hself
        · omega
        · rw [hself] at hsq; nlinarith
  · simp only [hkB, decide_false, Bool.false_xor, false_and, iff_false]
    -- Show bit k of compMask is false when k ≥ B
    have hk0 : k ≠ 0 := by unfold B at hkB; omega
    have hfalse : (decide (k = 0) || smallOddPrimes.any (fun p => (markMultiplesWith maskB p).testBit k)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
      refine ⟨hk0, fun p hp => ?_⟩
      rcases mem_smallOddPrimes_spec hp with ⟨_, hp3, hp_odd⟩
      rw [testBit_markMultiples p k hp3 hp_odd]
      simp [hkB]
    simp [hfalse]

lemma primeMask_lt : primeMask < 2 ^ B := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  cases h : primeMask.testBit k with
  | false => rfl
  | true =>
    have := (testBit_primeMask_iff k).mp h
    omega

/-! ## Section 4: Fast popcount and radix-8 prefix tree verification -/

def pop4 (n : ℕ) : ℕ :=
  match n &&& 15 with
  | 0 => 0
  | 1 | 2 | 4 | 8 => 1
  | 3 | 5 | 6 | 9 | 10 | 12 => 2
  | 7 | 11 | 13 | 14 => 3
  | _ => 4

def pop64 (x : ℕ) : ℕ :=
  pop4 x + pop4 (x >>> 4) + pop4 (x >>> 8) + pop4 (x >>> 12) +
  pop4 (x >>> 16) + pop4 (x >>> 20) + pop4 (x >>> 24) + pop4 (x >>> 28) +
  pop4 (x >>> 32) + pop4 (x >>> 36) + pop4 (x >>> 40) + pop4 (x >>> 44) +
  pop4 (x >>> 48) + pop4 (x >>> 52) + pop4 (x >>> 56) + pop4 (x >>> 60)

def countBits (x m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k => x.testBit k)).card

lemma countBits_zero (x : ℕ) : countBits x 0 = 0 := by
  simp [countBits]

lemma countBits_add (x a b : ℕ) :
    countBits x (a + b) = countBits x a + countBits (x >>> a) b := by
  unfold countBits
  let emb : ℕ ↪ ℕ := ⟨(a + ·), fun _ _ h => by dsimp at h; omega⟩
  have hemb : ∀ j, emb j = a + j := fun _ => rfl
  have hsplit : Finset.range (a + b) = Finset.range a ∪ (Finset.range b).map emb := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, hemb]
    constructor
    · intro hk
      by_cases hka : k < a
      · exact Or.inl hka
      · exact Or.inr ⟨k - a, by omega, by omega⟩
    · rintro (h | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range a).filter (fun k => x.testBit k))
      (((Finset.range b).map emb).filter (fun k => x.testBit k)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, hemb] at hk1 hk2
    rcases hk2.1 with ⟨j, _, rfl⟩
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  congr 1
  have hmap : (((Finset.range b).map emb).filter (fun k => x.testBit k)) =
      ((Finset.range b).filter (fun j => (x >>> a).testBit j)).map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_map, hemb, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hbit⟩
      exact ⟨j, ⟨hj, hbit⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hbit⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hbit⟩
  rw [hmap, Finset.card_map]

lemma countBits_and_mask (x w m : ℕ) (hm : m ≤ w) :
    countBits (x &&& ((1 <<< w) - 1)) m = countBits x m := by
  unfold countBits
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hbit⟩
    rw [Nat.testBit_and, testBit_mask] at hbit
    have hkw : k < w := by omega
    simp [hkw] at hbit
    exact ⟨hk, hbit⟩
  · rintro ⟨hk, hbit⟩
    refine ⟨hk, ?_⟩
    rw [Nat.testBit_and, testBit_mask]
    have hkw : k < w := by omega
    simp [hkw, hbit]

private def countBitsList (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => countBitsList x m + if x.testBit m then 1 else 0

private lemma countBitsList_eq (x m : ℕ) : countBitsList x m = countBits x m := by
  induction m with
  | zero => simp [countBitsList, countBits]
  | succ m ih =>
    unfold countBitsList countBits
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : m ∉ (Finset.range m).filter (fun k => x.testBit k) := by simp
    split_ifs with hbit
    · rw [Finset.card_insert_of_notMem hnot, ih]; rfl
    · rw [ih]; simp [countBits]

private theorem pop4_small : ∀ n < 16, pop4 n = countBitsList n 4 := by
  decide +kernel

lemma pop4_eq_countBits (x : ℕ) : pop4 x = countBits x 4 := by
  have hlt : x &&& 15 < 16 := by
    have h15 : 15 = (1 <<< 4) - 1 := by decide
    rw [h15]
    change x &&& ((1 <<< 4) - 1) < 2 ^ 4
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    rw [Nat.testBit_and, testBit_mask]
    have : ¬ k < 4 := by omega
    simp [this]
  have hpop : pop4 x = pop4 (x &&& 15) := by
    unfold pop4
    have h15 : (x &&& 15) &&& 15 = x &&& 15 := by
      apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_and]
    rw [h15]
  rw [hpop, pop4_small _ hlt, countBitsList_eq]
  have h15 : 15 = (1 <<< 4) - 1 := by decide
  rw [h15]
  exact countBits_and_mask x 4 4 le_rfl

lemma pop64_eq_countBits (x : ℕ) : pop64 x = countBits x 64 := by
  unfold pop64
  repeat rw [pop4_eq_countBits]
  have hsplit : ∀ k a, countBits x (a + k) = countBits x a + countBits (x >>> a) k :=
    fun k a => countBits_add x a k
  have h64 : countBits x 64 =
      countBits x 4 + countBits (x >>> 4) 4 + countBits (x >>> 8) 4 + countBits (x >>> 12) 4 +
      countBits (x >>> 16) 4 + countBits (x >>> 20) 4 + countBits (x >>> 24) 4 + countBits (x >>> 28) 4 +
      countBits (x >>> 32) 4 + countBits (x >>> 36) 4 + countBits (x >>> 40) 4 + countBits (x >>> 44) 4 +
      countBits (x >>> 48) 4 + countBits (x >>> 52) 4 + countBits (x >>> 56) 4 + countBits (x >>> 60) 4 := by
    rw [show (64 : ℕ) = 60 + 4 by rfl, countBits_add]
    rw [show (60 : ℕ) = 56 + 4 by rfl, countBits_add]
    rw [show (56 : ℕ) = 52 + 4 by rfl, countBits_add]
    rw [show (52 : ℕ) = 48 + 4 by rfl, countBits_add]
    rw [show (48 : ℕ) = 44 + 4 by rfl, countBits_add]
    rw [show (44 : ℕ) = 40 + 4 by rfl, countBits_add]
    rw [show (40 : ℕ) = 36 + 4 by rfl, countBits_add]
    rw [show (36 : ℕ) = 32 + 4 by rfl, countBits_add]
    rw [show (32 : ℕ) = 28 + 4 by rfl, countBits_add]
    rw [show (28 : ℕ) = 24 + 4 by rfl, countBits_add]
    rw [show (24 : ℕ) = 20 + 4 by rfl, countBits_add]
    rw [show (20 : ℕ) = 16 + 4 by rfl, countBits_add]
    rw [show (16 : ℕ) = 12 + 4 by rfl, countBits_add]
    rw [show (12 : ℕ) = 8 + 4 by rfl, countBits_add]
    rw [show (8 : ℕ) = 4 + 4 by rfl, countBits_add]
  exact h64.symm

def lookupTree : ℕ → PiTree → ℕ → ℕ × ℕ
  | 0, .leaf pref mask, _ => (pref, mask)
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, idx =>
    let sh := 3 * d
    let child := match (idx >>> sh) &&& 7 with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
      | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7
    lookupTree d child idx
  | _, _, _ => (0, 0)

def checkTree : ℕ → PiTree → ℕ → ℕ → Option ℕ
  | 0, .leaf pref mask, chunk, curPref =>
    if mask == chunk && pref == curPref then some (curPref + pop64 mask)
    else none
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, chunk, curPref =>
    let w := 64 <<< (3 * d)
    let m := (1 <<< w) - 1
    let s0 := chunk &&& m; let r0 := chunk >>> w
    let s1 := r0 &&& m;    let r1 := r0 >>> w
    let s2 := r1 &&& m;    let r2 := r1 >>> w
    let s3 := r2 &&& m;    let r3 := r2 >>> w
    let s4 := r3 &&& m;    let r4 := r3 >>> w
    let s5 := r4 &&& m;    let r5 := r4 >>> w
    let s6 := r5 &&& m;    let r6 := r5 >>> w
    let s7 := r6
    Option.bind (checkTree d c0 s0 curPref) fun p0 =>
    Option.bind (checkTree d c1 s1 p0) fun p1 =>
    Option.bind (checkTree d c2 s2 p1) fun p2 =>
    Option.bind (checkTree d c3 s3 p2) fun p3 =>
    Option.bind (checkTree d c4 s4 p3) fun p4 =>
    Option.bind (checkTree d c5 s5 p4) fun p5 =>
    Option.bind (checkTree d c6 s6 p5) fun p6 =>
    checkTree d c7 s7 p6
  | _, _, _, _ => none

private lemma testBit_false_of_lt_pow {x n k : ℕ} (hx : x < 2 ^ n) (hk : n ≤ k) :
    x.testBit k = false := by
  have hlt : x < 2 ^ k := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  decide

private lemma and_mask_lt_pow (x w : ℕ) : x &&& ((1 <<< w) - 1) < 2 ^ w := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [Nat.testBit_and, testBit_mask]
  have : ¬ k < w := by omega
  simp [this]

private lemma shiftRight_lt_pow {x w k : ℕ} (h : x < 2 ^ (w + k)) : x >>> w < 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow]
  rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 2) w), ← pow_add, Nat.add_comm]
  exact h

private lemma shiftRight_add (x a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_shiftRight, Nat.add_assoc]

private lemma slice_shiftRight_and (chunk w off : ℕ) (h64 : off + 64 ≤ w) :
    ((chunk &&& ((1 <<< w) - 1)) >>> off) &&& ((1 <<< 64) - 1) =
      (chunk >>> off) &&& ((1 <<< 64) - 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_mask]
  by_cases hk : k < 64
  · have hkw : off + k < w := by omega
    simp [hk, hkw]
  · simp [hk]

private lemma checkTree_sound (d : ℕ) :
    ∀ (t : PiTree) (chunk curPref endPref : ℕ),
      checkTree d t chunk curPref = some endPref →
      chunk < 2 ^ (64 * 8 ^ d) →
      endPref = curPref + countBits chunk (64 * 8 ^ d) ∧
      ∀ idx < 8 ^ d,
        lookupTree d t idx =
          (curPref + countBits chunk (64 * idx), (chunk >>> (64 * idx)) &&& ((1 <<< 64) - 1)) := by
  induction d with
  | zero =>
    intro t chunk curPref endPref hchk hlt
    cases t with
    | node _ _ _ _ _ _ _ _ => simp [checkTree] at hchk
    | leaf pref mask =>
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      split_ifs at hchk with heq
      · rcases heq with ⟨rfl, rfl⟩
        injection hchk with hend
        subst hend
        refine ⟨by simp [pop64_eq_countBits], ?_⟩
        intro idx hidx
        have hidx0 : idx = 0 := by omega
        subst hidx0
        simp only [lookupTree, Nat.mul_zero, countBits_zero, Nat.add_zero, Nat.shiftRight_zero]
        congr 1
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, testBit_mask]
        by_cases hk : k < 64
        · simp [hk]
        · simp only [hk, decide_false, Bool.and_false]
          exact testBit_false_of_lt_pow (n := 64) (by simpa using hlt) (by omega)
  | succ d ih =>
    intro t chunk curPref endPref hchk hlt
    cases t with
    | leaf _ _ => simp [checkTree] at hchk
    | node c0 c1 c2 c3 c4 c5 c6 c7 =>
      -- Unpack the 8 sequential checks
      dsimp only [checkTree] at hchk
      set w := 64 <<< (3 * d)
      have hw_eq : w = 64 * 8 ^ d := by
        dsimp only [w]
        rw [Nat.shiftLeft_eq, show (2 : ℕ) ^ (3 * d) = 8 ^ d by rw [pow_mul]; rfl]
      set m := (1 <<< w) - 1
      set s0 := chunk &&& m; set r0 := chunk >>> w
      set s1 := r0 &&& m;    set r1 := r0 >>> w
      set s2 := r1 &&& m;    set r2 := r1 >>> w
      set s3 := r2 &&& m;    set r3 := r2 >>> w
      set s4 := r3 &&& m;    set r4 := r3 >>> w
      set s5 := r4 &&& m;    set r5 := r4 >>> w
      set s6 := r5 &&& m;    set r6 := r5 >>> w
      -- Extract all 8 intermediate `some` results
      cases h0 : checkTree d c0 s0 curPref with | none => simp [h0] at hchk | some p0 =>
      simp only [h0, Option.bind_some] at hchk
      cases h1 : checkTree d c1 s1 p0 with | none => simp [h1] at hchk | some p1 =>
      simp only [h1, Option.bind_some] at hchk
      cases h2 : checkTree d c2 s2 p1 with | none => simp [h2] at hchk | some p2 =>
      simp only [h2, Option.bind_some] at hchk
      cases h3 : checkTree d c3 s3 p2 with | none => simp [h3] at hchk | some p3 =>
      simp only [h3, Option.bind_some] at hchk
      cases h4 : checkTree d c4 s4 p3 with | none => simp [h4] at hchk | some p4 =>
      simp only [h4, Option.bind_some] at hchk
      cases h5 : checkTree d c5 s5 p4 with | none => simp [h5] at hchk | some p5 =>
      simp only [h5, Option.bind_some] at hchk
      cases h6 : checkTree d c6 s6 p5 with | none => simp [h6] at hchk | some p6 =>
      simp only [h6, Option.bind_some] at hchk
      have h7 : checkTree d c7 r6 p6 = some endPref := hchk
      -- Shift identities for r0..r6
      have hr1 : r1 = chunk >>> (2 * w) := by dsimp only [r1, r0]; rw [shiftRight_add]; congr 1; omega
      have hr2 : r2 = chunk >>> (3 * w) := by dsimp only [r2]; rw [hr1, shiftRight_add]; congr 1; omega
      have hr3 : r3 = chunk >>> (4 * w) := by dsimp only [r3]; rw [hr2, shiftRight_add]; congr 1; omega
      have hr4 : r4 = chunk >>> (5 * w) := by dsimp only [r4]; rw [hr3, shiftRight_add]; congr 1; omega
      have hr5 : r5 = chunk >>> (6 * w) := by dsimp only [r5]; rw [hr4, shiftRight_add]; congr 1; omega
      have hr6 : r6 = chunk >>> (7 * w) := by dsimp only [r6]; rw [hr5, shiftRight_add]; congr 1; omega
      -- Size bounds on s0..s6, r6
      have h8w : 64 * 8 ^ (d + 1) = 8 * w := by rw [hw_eq, pow_succ]; ring
      have hs0_lt : s0 < 2 ^ (64 * 8 ^ d) := hw_eq ▸ and_mask_lt_pow chunk w
      have hs1_lt : s1 < 2 ^ (64 * 8 ^ d) := hw_eq ▸ and_mask_lt_pow r0 w
      have hs2_lt : s2 < 2 ^ (64 * 8 ^ d) := hw_eq ▸ and_mask_lt_pow r1 w
      have hs3_lt : s3 < 2 ^ (64 * 8 ^ d) := hw_eq ▸ and_mask_lt_pow r2 w
      have hs4_lt : s4 < 2 ^ (64 * 8 ^ d) := hw_eq ▸ and_mask_lt_pow r3 w
      have hs5_lt : s5 < 2 ^ (64 * 8 ^ d) := hw_eq ▸ and_mask_lt_pow r4 w
      have hs6_lt : s6 < 2 ^ (64 * 8 ^ d) := hw_eq ▸ and_mask_lt_pow r5 w
      have hr6_lt : r6 < 2 ^ (64 * 8 ^ d) := by
        rw [hr6, ← hw_eq]
        apply shiftRight_lt_pow
        have : 7 * w + w = 64 * 8 ^ (d + 1) := by omega
        rwa [this]
      -- Apply IH to all 8 children
      obtain ⟨hp0, hl0⟩ := ih c0 s0 curPref p0 h0 hs0_lt
      obtain ⟨hp1, hl1⟩ := ih c1 s1 p0 p1 h1 hs1_lt
      obtain ⟨hp2, hl2⟩ := ih c2 s2 p1 p2 h2 hs2_lt
      obtain ⟨hp3, hl3⟩ := ih c3 s3 p2 p3 h3 hs3_lt
      obtain ⟨hp4, hl4⟩ := ih c4 s4 p3 p4 h4 hs4_lt
      obtain ⟨hp5, hl5⟩ := ih c5 s5 p4 p5 h5 hs5_lt
      obtain ⟨hp6, hl6⟩ := ih c6 s6 p5 p6 h6 hs6_lt
      obtain ⟨hp7, hl7⟩ := ih c7 r6 p6 endPref h7 hr6_lt
      -- Relate prefix counts p0..p6, endPref to countBits chunk (j * w)
      have hc0 : countBits s0 (64 * 8 ^ d) = countBits chunk w := by
        rw [← hw_eq]; exact countBits_and_mask chunk w w le_rfl
      have hc1 : countBits s1 (64 * 8 ^ d) = countBits (chunk >>> w) w := by
        rw [← hw_eq]; exact countBits_and_mask r0 w w le_rfl
      have hc2 : countBits s2 (64 * 8 ^ d) = countBits (chunk >>> (2 * w)) w := by
        rw [← hw_eq, ← hr1]; exact countBits_and_mask r1 w w le_rfl
      have hc3 : countBits s3 (64 * 8 ^ d) = countBits (chunk >>> (3 * w)) w := by
        rw [← hw_eq, ← hr2]; exact countBits_and_mask r2 w w le_rfl
      have hc4 : countBits s4 (64 * 8 ^ d) = countBits (chunk >>> (4 * w)) w := by
        rw [← hw_eq, ← hr3]; exact countBits_and_mask r3 w w le_rfl
      have hc5 : countBits s5 (64 * 8 ^ d) = countBits (chunk >>> (5 * w)) w := by
        rw [← hw_eq, ← hr4]; exact countBits_and_mask r4 w w le_rfl
      have hc6 : countBits s6 (64 * 8 ^ d) = countBits (chunk >>> (6 * w)) w := by
        rw [← hw_eq, ← hr5]; exact countBits_and_mask r5 w w le_rfl
      have hc7 : countBits r6 (64 * 8 ^ d) = countBits (chunk >>> (7 * w)) w := by
        rw [← hw_eq, hr6]
      have hP0 : p0 = curPref + countBits chunk (1 * w) := by rw [hp0, hc0, one_mul]
      have hP1 : p1 = curPref + countBits chunk (2 * w) := by
        rw [hp1, hP0, hc1, Nat.add_assoc, show (2 : ℕ) * w = w + w by omega, countBits_add, one_mul]
      have hP2 : p2 = curPref + countBits chunk (3 * w) := by
        rw [hp2, hP1, hc2, Nat.add_assoc, show (3 : ℕ) * w = 2 * w + w by omega, countBits_add]
      have hP3 : p3 = curPref + countBits chunk (4 * w) := by
        rw [hp3, hP2, hc3, Nat.add_assoc, show (4 : ℕ) * w = 3 * w + w by omega, countBits_add]
      have hP4 : p4 = curPref + countBits chunk (5 * w) := by
        rw [hp4, hP3, hc4, Nat.add_assoc, show (5 : ℕ) * w = 4 * w + w by omega, countBits_add]
      have hP5 : p5 = curPref + countBits chunk (6 * w) := by
        rw [hp5, hP4, hc5, Nat.add_assoc, show (6 : ℕ) * w = 5 * w + w by omega, countBits_add]
      have hP6 : p6 = curPref + countBits chunk (7 * w) := by
        rw [hp6, hP5, hc6, Nat.add_assoc, show (7 : ℕ) * w = 6 * w + w by omega, countBits_add]
      have hP7 : endPref = curPref + countBits chunk (8 * w) := by
        rw [hp7, hP6, hc7, Nat.add_assoc, show (8 : ℕ) * w = 7 * w + w by omega, countBits_add]
      refine ⟨h8w ▸ hP7, ?_⟩
      intro idx hidx
      -- Note `lookupTree d` only inspects the low `3 * d` bits of `idx`!
      have hlookup_mod : ∀ (t' : PiTree) (a : ℕ), lookupTree d t' a = lookupTree d t' (a % 8 ^ d) := by
        clear * -
        induction d with
        | zero =>
          intro t' a; cases t' <;> rfl
        | succ d' ih' =>
          intro t' a
          cases t' with
          | leaf _ _ => rfl
          | node a0 a1 a2 a3 a4 a5 a6 a7 =>
            dsimp only [lookupTree]
            have hbit_eq : ((a >>> (3 * d')) &&& 7) = (((a % 8 ^ (d' + 1)) >>> (3 * d')) &&& 7) := by
              apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
              have h7 : (7 : ℕ) = (1 <<< 3) - 1 := by decide
              rw [h7, testBit_mask]
              by_cases hk : k < 3
              · simp only [hk, decide_true, Bool.and_true]
                have hpow : 8 ^ (d' + 1) = 2 ^ (3 * (d' + 1)) := by rw [pow_mul]; rfl
                rw [hpow, Nat.testBit_mod_two_pow]
                have : 3 * d' + k < 3 * (d' + 1) := by omega
                simp [this]
              · simp [hk]
            rw [hbit_eq]
            have hmod2 : (a % 8 ^ (d' + 1)) % 8 ^ d' = a % 8 ^ d' :=
              Nat.mod_mod_of_dvd a (pow_dvd_pow 8 (Nat.le_succ d'))
            rw [ih' _ a]; conv_rhs => rw [ih' _ (a % 8 ^ (d' + 1))]; rw [hmod2]
      set q := idx / 8 ^ d
      set rem := idx % 8 ^ d
      have hrem_lt : rem < 8 ^ d := Nat.mod_lt idx (pow_pos (by decide : 0 < 8) d)
      have hq_lt : q < 8 := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0 < 8) d)]
        simpa [pow_succ, Nat.mul_comm] using hidx
      have hidx_eq : idx = q * 8 ^ d + rem := by
        have := Nat.div_add_mod idx (8 ^ d); rw [Nat.mul_comm] at this; exact this.symm
      have htop : (idx >>> (3 * d)) &&& 7 = q := by
        have hpow : 2 ^ (3 * d) = 8 ^ d := by rw [pow_mul]; rfl
        rw [Nat.shiftRight_eq_div_pow, hpow]
        have h7 : 7 = (1 <<< 3) - 1 := by decide
        rw [h7]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, testBit_mask]
        by_cases hk : k < 3
        · simp [hk]; rfl
        · simp only [hk, decide_false, Bool.and_false]
          exact (testBit_false_of_lt_pow (n := 3) (by simpa using hq_lt) (by omega)).symm
      have h64idx : 64 * idx = q * w + 64 * rem := by
        rw [hidx_eq, hw_eq]; ring
      have h64rem_le : 64 * rem + 64 ≤ w := by
        rw [hw_eq]; omega
      -- Finish each of the 8 cases q = 0..7 uniformly
      dsimp only [lookupTree]
      rw [htop]
      have hcase (j : ℕ) (cj : PiTree) (pj : ℕ) (sj : ℕ)
          (hPj : pj = curPref + countBits chunk (j * w))
          (hlj : lookupTree d cj rem =
            (pj + countBits sj (64 * rem), (sj >>> (64 * rem)) &&& ((1 <<< 64) - 1)))
          (hsj_cnt : countBits sj (64 * rem) = countBits (chunk >>> (j * w)) (64 * rem))
          (hsj_bit : (sj >>> (64 * rem)) &&& ((1 <<< 64) - 1) =
            (chunk >>> (j * w + 64 * rem)) &&& ((1 <<< 64) - 1))
          (hqj : q = j) :
          lookupTree d cj idx =
            (curPref + countBits chunk (64 * idx), (chunk >>> (64 * idx)) &&& ((1 <<< 64) - 1)) := by
        rw [hlookup_mod cj idx, hlj, hPj, hsj_cnt, hsj_bit, h64idx, hqj, Nat.add_assoc,
          ← countBits_add]
      have h_and_case (j : ℕ) (cj : PiTree) (pj : ℕ) (rj : ℕ)
          (hrj : rj = chunk >>> (j * w))
          (hPj : pj = curPref + countBits chunk (j * w))
          (hlj : lookupTree d cj rem =
            (pj + countBits (rj &&& m) (64 * rem), ((rj &&& m) >>> (64 * rem)) &&& ((1 <<< 64) - 1)))
          (hqj : q = j) :
          lookupTree d cj idx =
            (curPref + countBits chunk (64 * idx), (chunk >>> (64 * idx)) &&& ((1 <<< 64) - 1)) := by
        refine hcase j cj pj (rj &&& m) hPj hlj ?_ ?_ hqj
        · rw [hrj]; exact countBits_and_mask _ w (64 * rem) (by omega)
        · rw [slice_shiftRight_and rj w (64 * rem) h64rem_le, hrj, shiftRight_add]
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7
      · rw [hq0]; exact h_and_case 0 c0 curPref chunk (by simp) (by simp [countBits_zero]) (hl0 rem hrem_lt) hq0
      · rw [hq1]; exact h_and_case 1 c1 p0 r0 (by simp [r0]) hP0 (hl1 rem hrem_lt) hq1
      · rw [hq2]; exact h_and_case 2 c2 p1 r1 hr1 hP1 (hl2 rem hrem_lt) hq2
      · rw [hq3]; exact h_and_case 3 c3 p2 r2 hr2 hP2 (hl3 rem hrem_lt) hq3
      · rw [hq4]; exact h_and_case 4 c4 p3 r3 hr3 hP3 (hl4 rem hrem_lt) hq4
      · rw [hq5]; exact h_and_case 5 c5 p4 r4 hr4 hP4 (hl5 rem hrem_lt) hq5
      · rw [hq6]; exact h_and_case 6 c6 p5 r5 hr5 hP5 (hl6 rem hrem_lt) hq6
      · rw [hq7]
        exact hcase 7 c7 p6 r6 hP6 (hl7 rem hrem_lt) (by rw [hr6]) (by rw [hr6, shiftRight_add]) hq7

/-- Single pure-kernel certification of the entire `piTree` up to `D0 = 524,288`. -/
theorem piTree_valid : checkTree 4 piTree primeMask 0 = some totalOddPrimes := by
  decide +kernel

/-! ## Section 5: `O(1)`-depth `piFast` and `isPrimeFast` with exact soundness -/

def oddPrimePrefix (m : ℕ) : ℕ :=
  if B ≤ m then totalOddPrimes
  else
    let (pref, bits) := lookupTree 4 piTree (m >>> 6)
    pref + pop64 (bits &&& ((1 <<< (m &&& 63)) - 1))

/-- Fast pure-kernel prime-counting function (exact for all `n ≤ 524,288`). -/
def piFast (n : ℕ) : ℕ :=
  if n < 2 then 0 else 1 + oddPrimePrefix ((n + 1) >>> 1)

/-- Fast pure-kernel primality predicate (exact for all `n ≤ 524,288`). -/
def isPrimeFast (n : ℕ) : Bool :=
  if n == 2 then true
  else if n % 2 == 0 || n < 3 then false
  else
    let idx := n >>> 1
    if B ≤ idx then false
    else
      let (_, bits) := lookupTree 4 piTree (idx >>> 6)
      bits.testBit (idx &&& 63)

lemma oddPrimePrefix_eq_countBits (m : ℕ) (hm : m ≤ B) :
    oddPrimePrefix m = countBits primeMask m := by
  have hsound := checkTree_sound 4 piTree primeMask 0 totalOddPrimes piTree_valid
    (by rw [show (64 * 8 ^ 4 : ℕ) = B by decide]; exact primeMask_lt)
  unfold oddPrimePrefix
  by_cases hmB : B ≤ m
  · have heq : m = B := by omega
    subst heq
    simp only [le_rfl, ↓reduceIte]
    have h1 := hsound.1
    rw [Nat.zero_add, show (64 * 8 ^ 4 : ℕ) = B by decide] at h1
    exact h1
  · simp only [hmB, ↓reduceIte]
    have hm_lt : m < B := by omega
    have hblk_lt : m >>> 6 < 8 ^ 4 := by
      rw [Nat.shiftRight_eq_div_pow]; unfold B at hm_lt; omega
    have hlu := hsound.2 (m >>> 6) hblk_lt
    rw [hlu]
    dsimp only
    rw [Nat.zero_add, pop64_eq_countBits]
    have hrem_eq : m &&& 63 = m % 64 := by
      have h63 : 63 = (1 <<< 6) - 1 := by decide
      rw [h63]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, testBit_mask, show (64 : ℕ) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow]
      by_cases hk : k < 6 <;> simp [hk]
    have hblk_eq : m >>> 6 = m / 64 := by rw [Nat.shiftRight_eq_div_pow]
    have hrem_lt : m &&& 63 < 64 := by rw [hrem_eq]; exact Nat.mod_lt m (by decide)
    have hmask_and : (((primeMask >>> (64 * (m >>> 6))) &&& ((1 <<< 64) - 1)) &&&
        ((1 <<< (m &&& 63)) - 1)) =
        (primeMask >>> (64 * (m >>> 6))) &&& ((1 <<< (m &&& 63)) - 1) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, testBit_mask]
      by_cases hk : k < m &&& 63
      · have hk64 : k < 64 := by omega
        simp [hk, hk64]
      · simp [hk]
    rw [hmask_and]
    have hcb : countBits ((primeMask >>> (64 * (m >>> 6))) &&& ((1 <<< (m &&& 63)) - 1)) 64 =
        countBits (primeMask >>> (64 * (m >>> 6))) (m &&& 63) := by
      conv_lhs => arg 2; rw [show (64 : ℕ) = (m &&& 63) + (64 - (m &&& 63)) by omega]
      rw [countBits_add, countBits_and_mask _ _ _ le_rfl]
      have hzero : countBits (((primeMask >>> (64 * (m >>> 6))) &&& ((1 <<< (m &&& 63)) - 1)) >>>
          (m &&& 63)) (64 - (m &&& 63)) = 0 := by
        unfold countBits
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _
        rw [Nat.testBit_shiftRight, Nat.testBit_and, testBit_mask]
        have : ¬ (m &&& 63) + k < m &&& 63 := by omega
        simp [this]
      rw [hzero, Nat.add_zero]
    rw [hcb, ← countBits_add, hblk_eq, hrem_eq, Nat.div_add_mod]

/-- Exact soundness of `piFast` for all `n ≤ 524,288`. -/
theorem piFast_eq_primeCounting (n : ℕ) (hn : n ≤ D0) :
    piFast n = Nat.primeCounting n := by
  unfold piFast
  by_cases hn2 : n < 2
  · simp only [hn2, ↓reduceIte]
    have hn_cases : n = 0 ∨ n = 1 := by omega
    rcases hn_cases with rfl | rfl <;> decide
  · simp only [hn2, ↓reduceIte]
    set m := (n + 1) >>> 1
    have hm_eq : m = (n + 1) / 2 := by dsimp only [m]; rw [Nat.shiftRight_eq_div_pow]
    have hm_le : m ≤ B := by unfold B D0 at *; omega
    rw [oddPrimePrefix_eq_countBits m hm_le, primeCounting_eq_card_filter]
    unfold countBits
    -- Biject `(Finset.range (n + 1)).filter Nat.Prime` with `{2} ∪ (image (2*·+1) of range m filter primeMask)`
    have h2mem : 2 ∈ (Finset.range (n + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    let embOdd : ℕ ↪ ℕ := ⟨(fun k => 2 * k + 1), fun _ _ h => by dsimp at h; omega⟩
    have hembOdd : ∀ k, embOdd k = 2 * k + 1 := fun _ => rfl
    have hodd_set : ((Finset.range (n + 1)).filter Nat.Prime).erase 2 =
        ((Finset.range m).filter (fun k => primeMask.testBit k)).map embOdd := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_map, hembOdd]
      constructor
      · rintro ⟨hp2, hpn, hpr⟩
        have hp_odd : p % 2 = 1 := by
          rcases hpr.eq_two_or_odd with rfl | h
          · exact absurd rfl hp2
          · exact h
        refine ⟨p / 2, ⟨by omega, ?_⟩, by omega⟩
        rw [testBit_primeMask_iff]
        refine ⟨by omega, ?_⟩
        rwa [show 2 * (p / 2) + 1 = p by omega]
      · rintro ⟨k, ⟨hkm, hbit⟩, rfl⟩
        rw [testBit_primeMask_iff] at hbit
        exact ⟨by omega, by omega, hbit.2⟩
    have hcard := Finset.card_erase_add_one h2mem
    rw [hodd_set, Finset.card_map] at hcard
    omega

/-- Exact soundness of `isPrimeFast` for all `n ≤ 524,288`. -/
theorem isPrimeFast_iff (n : ℕ) (hn : n ≤ D0) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  by_cases h2 : n = 2
  · subst h2; simp [Nat.prime_two]
  · simp only [beq_iff_eq, h2, ↓reduceIte]
    by_cases heven : n % 2 = 0 ∨ n < 3
    · have hc : (n % 2 == 0 || decide (n < 3)) = true := by
        rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact heven
      rw [hc]
      simp only [↓reduceIte, Bool.false_eq_true, false_iff]
      intro hp
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact h2 rfl
      · have := hp.two_le; omega
    · push Not at heven
      have hc : (n % 2 == 0 || decide (n < 3)) = false := by
        rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        exact ⟨heven.1, by omega⟩
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      set idx := n >>> 1
      have hidx_eq : idx = n / 2 := by dsimp only [idx]; rw [Nat.shiftRight_eq_div_pow]
      have hidx_lt : idx < B := by unfold B D0 at *; omega
      have hnotB : ¬ B ≤ idx := by omega
      simp only [hnotB, ↓reduceIte]
      have hsound := checkTree_sound 4 piTree primeMask 0 totalOddPrimes piTree_valid
        (by rw [show (64 * 8 ^ 4 : ℕ) = B by decide]; exact primeMask_lt)
      have hblk_lt : idx >>> 6 < 8 ^ 4 := by
        rw [Nat.shiftRight_eq_div_pow]; unfold B at hidx_lt; omega
      rw [hsound.2 (idx >>> 6) hblk_lt]
      dsimp only
      have hrem_eq : idx &&& 63 = idx % 64 := by
        have h63 : 63 = (1 <<< 6) - 1 := by decide
        rw [h63]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, testBit_mask, show (64 : ℕ) = 2 ^ 6 by decide, Nat.testBit_mod_two_pow]
        by_cases hk : k < 6 <;> simp [hk]
      have hblk_eq : idx >>> 6 = idx / 64 := by rw [Nat.shiftRight_eq_div_pow]
      have hrem_lt : idx &&& 63 < 64 := by rw [hrem_eq]; exact Nat.mod_lt idx (by decide)
      rw [Nat.testBit_and, testBit_mask, decide_eq_true hrem_lt, Bool.and_true,
        Nat.testBit_shiftRight, hblk_eq, hrem_eq, Nat.div_add_mod, testBit_primeMask_iff]
      have hn_eq : 2 * idx + 1 = n := by omega
      rw [hn_eq]
      exact ⟨fun h => h.2, fun h => ⟨hidx_lt, h⟩⟩

end GcdOmegaGraphChromaticNumber.PrimeSieve
