/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.Elementary
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4: The four-class colouring and k-free reduction

Pure-kernel formalization of Section 4 of the proof:
- `iota`, `sigma`, `IsOddPrimeList`, `listW`, `listV`, `listMax`, `listSigma`, `IsLightQ`, `IsHeavyQ`
- Lemmas 4.1–4.5 (properties of parts `Z`, `C`, `L`, `H` and heavy prefixes `prefixD`, `heavyQ`)
- Lemma 4.6 (rank reservation / Hall's condition for nested thresholds)
- Theorem 4.7 + Lemma 4.8 (`fourClass_upper_of_kfree`): `k`-free master reduction used by
  Sections 6 (`NC`), 7 (`HC`), and 8 (`AnalyticTail`).

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber

/-! ## Section 1: `iota`, `sigma`, and sorted prime-factor list decomposition -/

/-- Prime rank `ι(p) = π(p) - 1`. Satisfies `ι(2) = 0`, `ι(3) = 1`, `ι(5) = 2`. -/
def iota (p : ℕ) : ℕ := Nat.primeCounting p - 1

/-- Sum of prime ranks with multiplicity: `σ(m) = ∑_{p ∈ primeFactorsList m} ι(p)`. -/
def sigma (m : ℕ) : ℕ := (m.primeFactorsList.map iota).sum

/-- Predicate for a sorted list of odd primes (`≥ 3`). -/
def IsOddPrimeList (L : List ℕ) : Prop :=
  L.Pairwise (· ≤ ·) ∧ ∀ p ∈ L, p.Prime ∧ 3 ≤ p

/-- Weight `w(Q) = ∏_{q ∈ Q} (q / 2)` as an exact rational. -/
def listW (L : List ℕ) : ℚ := (L.prod : ℚ) / (2 : ℚ) ^ L.length

/-- Last entry of the list, or `0` if empty. For a nonempty nondecreasing list it is the maximum. -/
def listMax (L : List ℕ) : ℕ := L.getLastD 0

/-- Prefix weight `V(Q) = w(Q \ {P(Q)}) = listW Q.dropLast`. -/
def listV (L : List ℕ) : ℚ := listW L.dropLast

/-- Sum of `iota` over a list of primes. -/
def listSigma (L : List ℕ) : ℕ := (L.map iota).sum

/-- Light `k`-free family `ℒ(R)` (represented as sorted lists of odd primes). -/
def IsLightQ (R : ℚ) (Q : List ℕ) : Prop :=
  IsOddPrimeList Q ∧ 2 ≤ Q.length ∧ listW Q ≤ R / 2

/-- Heavy `k`-free family `ℋ(R)` (represented as sorted lists of odd primes). -/
def IsHeavyQ (R : ℚ) (Q : List ℕ) : Prop :=
  IsOddPrimeList Q ∧ 2 ≤ Q.length ∧ listV Q * (listMax Q : ℚ) ^ 2 ≤ R

lemma iota_two : iota 2 = 0 := by
  unfold iota
  have h : Nat.primeCounting 2 = 1 := by decide
  omega

lemma iota_add_one {p : ℕ} (hp : p.Prime) : iota p + 1 = Nat.primeCounting p := by
  unfold iota
  have h := primeCounting_pos_of_prime hp
  omega

lemma iota_pos_of_odd_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : 1 ≤ iota p := by
  unfold iota
  have h1 : Nat.primeCounting 2 < Nat.primeCounting p :=
    primeCounting_strictMono_prime Nat.prime_two hp (by omega)
  have h2 : Nat.primeCounting 2 = 1 := by decide
  omega

lemma iota_strictMono_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    iota p < iota q := by
  have hp1 := iota_add_one hp
  have hq1 := iota_add_one hq
  have hlt' := primeCounting_strictMono_prime hp hq hlt
  omega

lemma iota_inj_on_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (heq : iota p = iota q) :
    p = q := by
  have hp1 := iota_add_one hp
  have hq1 := iota_add_one hq
  exact primeCounting_inj_on_primes hp hq (by omega)

lemma iota_mono {a b : ℕ} (hab : a ≤ b) : iota a ≤ iota b := by
  unfold iota
  exact Nat.sub_le_sub_right (Nat.monotone_primeCounting hab) 1

lemma sigma_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sigma (a * b) = sigma a + sigma b := by
  unfold sigma
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [(hperm.map iota).sum_eq, List.map_append, List.sum_append]

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = iota p := by
  unfold sigma
  rw [Nat.primeFactorsList_prime hp]
  simp

lemma listSigma_replicate_two (v : ℕ) : listSigma (List.replicate v 2) = 0 := by
  induction v with
  | zero => simp [listSigma]
  | succ v ih =>
    rw [List.replicate_succ, listSigma, List.map_cons, List.sum_cons, iota_two, zero_add]
    exact ih

/-- Two `Pairwise (· ≤ ·)` lists of `ℕ` that are permutations of each other are equal. -/
lemma eq_of_perm_of_pairwise_le {l₁ l₂ : List ℕ} (hperm : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ := by
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) h₁ h₂

/-- `primeFactorsList` of `2^v * u` (`u` odd, positive) splits cleanly as `replicate v 2 ++ u.primeFactorsList`. -/
lemma primeFactorsList_two_pow_mul_odd {v u : ℕ} (_hodd : ¬ 2 ∣ u) (hu : 0 < u) :
    (2 ^ v * u).primeFactorsList = List.replicate v 2 ++ u.primeFactorsList := by
  have h2v_ne : 2 ^ v ≠ 0 := (pow_pos (by decide : 0 < 2) v).ne'
  have hperm : (2 ^ v * u).primeFactorsList.Perm (List.replicate v 2 ++ u.primeFactorsList) := by
    have h1 := Nat.perm_primeFactorsList_mul h2v_ne hu.ne'
    rw [Nat.prime_two.primeFactorsList_pow] at h1
    exact h1
  have hsort1 : (2 ^ v * u).primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted _).pairwise
  have hsort_u : u.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted u).pairwise
  have hsort2 : (List.replicate v 2 ++ u.primeFactorsList).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, hsort_u, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro a ha b hb
      rw [List.mem_replicate] at ha
      rw [ha.2]
      exact (Nat.prime_of_mem_primeFactorsList hb).two_le
  exact eq_of_perm_of_pairwise_le hperm hsort1 hsort2

lemma isOddPrimeList_primeFactorsList_odd {u : ℕ} (hodd : ¬ 2 ∣ u) :
    IsOddPrimeList u.primeFactorsList := by
  refine ⟨(Nat.primeFactorsList_sorted u).pairwise, ?_⟩
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactorsList hp
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact hodd (Nat.dvd_of_mem_primeFactorsList hp)
  have h2 := hpr.two_le
  exact ⟨hpr, by omega⟩

lemma two_pow_dvd_iff_of_odd {k v u : ℕ} (hodd : ¬ 2 ∣ u) :
    2 ^ k ∣ 2 ^ v * u ↔ k ≤ v := by
  constructor
  · intro hdvd
    by_contra hlt
    have hvk : v < k := by omega
    have hcop : Nat.Coprime (2 ^ (k - v)) u := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact hodd
    have h1 : 2 ^ v * 2 ^ (k - v) ∣ 2 ^ v * u := by
      rwa [← pow_add, show v + (k - v) = k by omega]
    have h2 : 2 ^ (k - v) ∣ u := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) v)).mp h1
    have h3 : 2 ∣ 2 ^ (k - v) := dvd_pow_self 2 (by omega)
    exact hodd (dvd_trans h3 h2)
  · intro hkv
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hkv) u

/-- Product minimality of prefix: if `l₁` is a subpermutation of a sorted list `l₂`, then
`(l₂.take l₁.length).prod ≤ l₁.prod`. -/
lemma prod_take_le_of_subperm {l₁ l₂ : List ℕ} (hsub : l₁.Subperm l₂)
    (hsort : l₂.Pairwise (· ≤ ·)) :
    (l₂.take l₁.length).prod ≤ l₁.prod := by
  induction l₂ generalizing l₁ with
  | nil =>
    rcases hsub with ⟨l', hperm, hsublist⟩
    cases hsublist
    have hnil : l₁ = [] := hperm.nil_eq.symm
    simp [hnil]
  | cons a l₂ ih =>
    rw [List.pairwise_cons] at hsort
    cases l₁ with
    | nil => simp
    | cons x xs =>
      by_cases ha : a ∈ x :: xs
      · let l' := (x :: xs).erase a
        have hperm : (x :: xs).Perm (a :: l') := List.perm_cons_erase ha
        have hsub' : l'.Subperm l₂ := by
          have h1 : (a :: l').Subperm (a :: l₂) := hperm.symm.subperm.trans hsub
          exact (List.subperm_cons a).mp h1
        have hlen : (x :: xs).length = l'.length + 1 := by
          have := hperm.length_eq
          simp only [List.length_cons] at this ⊢
          omega
        have hprod : (x :: xs).prod = a * l'.prod := by
          rw [hperm.prod_eq, List.prod_cons]
        rw [hlen, List.take_succ_cons, List.prod_cons, hprod]
        exact Nat.mul_le_mul_left a (ih hsub' hsort.2)
      · have hsub_tail : (x :: xs).Subperm l₂ := by
          rcases hsub with ⟨l', hperm, hsublist⟩
          cases hsublist with
          | cons _ hsub' => exact ⟨l', hperm, hsub'⟩
          | cons_cons _ hsub' =>
            exfalso
            exact ha (hperm.mem_iff.mp (by simp))
        have hx_mem : x ∈ l₂ := hsub_tail.subset (by simp)
        have hax : a ≤ x := hsort.1 x hx_mem
        have hxs_sub : xs.Subperm l₂ := (List.sublist_cons_self x xs).subperm.trans hsub_tail
        simp only [List.length_cons, List.take_succ_cons, List.prod_cons]
        exact Nat.mul_le_mul hax (ih hxs_sub hsort.2)

/-- For any divisor `g ∣ m` (`m > 0`) with `Ω(g) = k`, `(m.primeFactorsList.take k).prod ≤ g`. -/
lemma prod_take_primeFactorsList_le_of_dvd {g m k : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (hΩ : g.primeFactorsList.length = k) :
    (m.primeFactorsList.take k).prod ≤ g := by
  rcases hg with ⟨c, rfl⟩
  have hg_pos : 0 < g := Nat.pos_of_mul_pos_right hm
  have hc_pos : 0 < c := Nat.pos_of_mul_pos_left hm
  have hperm := Nat.perm_primeFactorsList_mul hg_pos.ne' hc_pos.ne'
  have hsub : g.primeFactorsList.Subperm (g * c).primeFactorsList :=
    (List.sublist_append_left g.primeFactorsList c.primeFactorsList).subperm.trans hperm.symm.subperm
  have hle := prod_take_le_of_subperm hsub (Nat.primeFactorsList_sorted (g * c)).pairwise
  rw [hΩ, Nat.prod_primeFactorsList hg_pos.ne'] at hle
  exact hle

/-! ## Section 2: `IsOddPrimeList`, `listW`, `listV`, `listMax` helpers -/

lemma listMax_eq_getLast {L : List ℕ} (hne : L ≠ []) : listMax L = L.getLast hne := by
  unfold listMax
  induction L with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp [List.getLastD, List.getLast]

lemma isOddPrimeList_take {L : List ℕ} (hL : IsOddPrimeList L) (n : ℕ) :
    IsOddPrimeList (L.take n) := by
  refine ⟨hL.1.sublist (List.take_sublist n L), ?_⟩
  intro p hp
  exact hL.2 p (List.mem_of_mem_take hp)

lemma isOddPrimeList_dropLast {L : List ℕ} (hL : IsOddPrimeList L) :
    IsOddPrimeList L.dropLast := by
  refine ⟨hL.1.sublist (List.dropLast_sublist L), ?_⟩
  intro p hp
  exact hL.2 p (List.dropLast_sublist L |>.subset hp)

lemma prod_eq_dropLast_mul_max {L : List ℕ} (hne : L ≠ []) :
    L.prod = L.dropLast.prod * listMax L := by
  have h := List.dropLast_append_getLast hne
  rw [listMax_eq_getLast hne]
  conv_lhs => rw [← h]
  rw [List.prod_append, List.prod_singleton]

lemma listMax_mem {L : List ℕ} (hne : L ≠ []) : listMax L ∈ L := by
  rw [listMax_eq_getLast hne]
  exact List.getLast_mem hne

lemma le_listMax_of_mem {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {p : ℕ} (hp : p ∈ L) :
    p ≤ listMax L := by
  have hne : L ≠ [] := List.ne_nil_of_mem hp
  rw [listMax_eq_getLast hne]
  have hsplit := List.dropLast_append_getLast hne
  rw [← hsplit] at hsort hp
  rw [List.pairwise_append] at hsort
  rw [List.mem_append, List.mem_singleton] at hp
  rcases hp with h1 | rfl
  · exact hsort.2.2 p h1 _ (by simp)
  · exact le_rfl

lemma listW_pos (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) : 0 < listW L := by
  unfold listW
  have hprod : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (hL a (by simp)) (ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)))
  positivity

lemma listW_ge_three_halves_pow {L : List ℕ} (hL : IsOddPrimeList L) :
    (3 / 2 : ℚ) ^ L.length ≤ listW L := by
  unfold listW
  have h3 : 3 ^ L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p ps ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      have hp := hL.2 p (by simp)
      have hps : IsOddPrimeList ps :=
        ⟨(List.pairwise_cons.mp hL.1).2, fun q hq => hL.2 q (List.mem_cons_of_mem _ hq)⟩
      exact Nat.mul_le_mul hp.2 (ih hps)
  rw [div_pow]
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ L.length := by positivity
  rw [div_le_div_iff_of_pos_right h2pos]
  exact_mod_cast h3

lemma listV_ge_three_halves {Q : List ℕ} (hQ : IsOddPrimeList Q) (hlen : 2 ≤ Q.length) :
    (3 / 2 : ℚ) ≤ listV Q := by
  unfold listV
  have hdl := isOddPrimeList_dropLast hQ
  have hpow := listW_ge_three_halves_pow hdl
  have hdl_len : 1 ≤ Q.dropLast.length := by rw [List.length_dropLast]; omega
  have h1 : (3 / 2 : ℚ) ^ 1 ≤ (3 / 2 : ℚ) ^ Q.dropLast.length :=
    pow_le_pow_right₀ (by norm_num) hdl_len
  simpa using le_trans h1 hpow

lemma listV_pos {Q : List ℕ} (hQ : IsOddPrimeList Q) : 0 < listV Q :=
  listW_pos Q.dropLast (fun p hp => (isOddPrimeList_dropLast hQ).2 p hp |>.1.pos)

lemma listW_eq_listV_mul_half_max {Q : List ℕ} (hne : Q ≠ []) :
    listW Q = listV Q * ((listMax Q : ℚ) / 2) := by
  unfold listV listW
  rw [prod_eq_dropLast_mul_max hne, List.length_dropLast]
  have hlen : 1 ≤ Q.length := List.length_pos_of_ne_nil hne
  have hpow : (2 : ℚ) ^ Q.length = (2 : ℚ) ^ (Q.length - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hlen]
  rw [Nat.cast_mul, hpow]
  ring

lemma listMax_le_two_thirds_of_isLightQ {R : ℚ} {Q : List ℕ} (hQ : IsLightQ R Q) :
    (listMax Q : ℚ) ≤ 2 * R / 3 := by
  rcases hQ with ⟨hodd, hlen, hw⟩
  have hne : Q ≠ [] := by intro h; simp [h] at hlen
  have hV := listV_ge_three_halves hodd hlen
  have heq := listW_eq_listV_mul_half_max hne
  rw [heq] at hw
  have hm_nonneg : (0 : ℚ) ≤ listMax Q := Nat.cast_nonneg _
  have h1 : (3 / 2 : ℚ) * ((listMax Q : ℚ) / 2) ≤ listV Q * ((listMax Q : ℚ) / 2) :=
    mul_le_mul_of_nonneg_right hV (by linarith)
  linarith

/-- Distinct `IsOddPrimeList`s have distinct products (unique prime factorization). -/
lemma isOddPrimeList_prod_inj {L₁ L₂ : List ℕ} (h₁ : IsOddPrimeList L₁)
    (h₂ : IsOddPrimeList L₂) (heq : L₁.prod = L₂.prod) : L₁ = L₂ := by
  have hpf1 : L₁.prod.primeFactorsList = L₁ :=
    (Nat.primeFactorsList_unique rfl (fun p hp => (h₁.2 p hp).1)).symm.eq_of_pairwise
      (fun _ _ _ _ a b => le_antisymm a b) (Nat.primeFactorsList_sorted _).pairwise h₁.1
  have hpf2 : L₂.prod.primeFactorsList = L₂ :=
    (Nat.primeFactorsList_unique rfl (fun p hp => (h₂.2 p hp).1)).symm.eq_of_pairwise
      (fun _ _ _ _ a b => le_antisymm a b) (Nat.primeFactorsList_sorted _).pairwise h₂.1
  rw [← hpf1, ← hpf2, heq]

/-- Lemma 4.8(d): `listV Q` determines `Q.dropLast` (so `Q ↦ (listV Q, listMax Q)` is injective
on nonempty `IsOddPrimeList`s). -/
lemma isOddPrimeList_listW_inj {L₁ L₂ : List ℕ} (h₁ : IsOddPrimeList L₁)
    (h₂ : IsOddPrimeList L₂) (heq : listW L₁ = listW L₂) : L₁ = L₂ := by
  unfold listW at heq
  have h21 : (0 : ℚ) < (2 : ℚ) ^ L₁.length := by positivity
  have h22 : (0 : ℚ) < (2 : ℚ) ^ L₂.length := by positivity
  have hmul : (L₁.prod : ℚ) * (2 : ℚ) ^ L₂.length = (L₂.prod : ℚ) * (2 : ℚ) ^ L₁.length := by
    rwa [div_eq_div_iff h21.ne' h22.ne'] at heq
  have hnat : L₁.prod * 2 ^ L₂.length = L₂.prod * 2 ^ L₁.length := by exact_mod_cast hmul
  have hodd_prod : ∀ L : List ℕ, IsOddPrimeList L → ¬ 2 ∣ L.prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons p ps ih =>
      rw [List.prod_cons]
      intro hdvd
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hdvd with h2p | h2ps
      · have hp := hL.2 p (by simp)
        have hle := Nat.le_of_dvd hp.1.pos h2p
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp h2p
        omega
      · exact ih ⟨(List.pairwise_cons.mp hL.1).2, fun q hq => hL.2 q (List.mem_cons_of_mem _ hq)⟩ h2ps
  have ho1 := hodd_prod L₁ h₁
  have ho2 := hodd_prod L₂ h₂
  have hlen_eq : L₁.length = L₂.length := by
    have h12 : 2 ^ L₁.length ∣ 2 ^ L₂.length * L₁.prod := by
      rw [Nat.mul_comm, hnat, Nat.mul_comm]
      exact dvd_mul_right _ _
    have h21' : 2 ^ L₂.length ∣ 2 ^ L₁.length * L₂.prod := by
      rw [Nat.mul_comm, ← hnat, Nat.mul_comm]
      exact dvd_mul_right _ _
    have hle1 := (two_pow_dvd_iff_of_odd ho1).mp h12
    have hle2 := (two_pow_dvd_iff_of_odd ho2).mp h21'
    omega
  rw [hlen_eq] at hnat
  have hprod_eq : L₁.prod = L₂.prod :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) L₂.length) hnat
  exact isOddPrimeList_prod_inj h₁ h₂ hprod_eq

lemma isOddPrimeList_pair_inj {Q₁ Q₂ : List ℕ} (h₁ : IsOddPrimeList Q₁) (h₂ : IsOddPrimeList Q₂)
    (hne₁ : Q₁ ≠ []) (hne₂ : Q₂ ≠ [])
    (hV : listV Q₁ = listV Q₂) (hP : listMax Q₁ = listMax Q₂) : Q₁ = Q₂ := by
  have hdl : Q₁.dropLast = Q₂.dropLast :=
    isOddPrimeList_listW_inj (isOddPrimeList_dropLast h₁) (isOddPrimeList_dropLast h₂) hV
  have hmax1 : listMax Q₁ = Q₁.getLast hne₁ := listMax_eq_getLast hne₁
  have hmax2 : listMax Q₂ = Q₂.getLast hne₂ := listMax_eq_getLast hne₂
  rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂, hdl, ← hmax1,
    ← hmax2, hP]

/-! ## Section 3: Lemma 4.6 (Rank reservation via Finset induction) -/

/-- Lemma 4.6 (Hall / rank reservation for nested threshold intervals):
If every `a ∈ s` satisfies `#{b ∈ s | t a ≤ t b} ≤ B - t a`, then there exists an assignment
`r : α → ℕ` that is injective on `s` with `t a < r a ≤ B` for every `a ∈ s`. -/
theorem rank_reservation {α : Type*} [DecidableEq α] (s : Finset α) (B : ℕ) (t : α → ℕ)
    (hall : ∀ a ∈ s, (s.filter (fun b => t a ≤ t b)).card ≤ B - t a) :
    ∃ r : α → ℕ, (∀ a ∈ s, t a < r a ∧ r a ≤ B) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a ≠ r b) := by
  induction hcard : s.card generalizing s B with
  | zero =>
    have hempty : s = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro a ha; simp [hempty] at ha
    · intro a ha; simp [hempty] at ha
  | succ m ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s t hne
    have ha₀_self : a₀ ∈ s.filter (fun b => t a₀ ≤ t b) :=
      Finset.mem_filter.mpr ⟨ha₀, le_rfl⟩
    have hcard_pos : 1 ≤ (s.filter (fun b => t a₀ ≤ t b)).card :=
      Finset.card_pos.mpr ⟨a₀, ha₀_self⟩
    have hta₀_lt : t a₀ < B := by
      have h := hall a₀ ha₀
      omega
    set s' := s.erase a₀
    have hs'_card : s'.card = m := by
      rw [Finset.card_erase_of_mem ha₀, hcard]; omega
    have hall' : ∀ a ∈ s', (s'.filter (fun b => t a ≤ t b)).card ≤ (B - 1) - t a := by
      intro a ha
      have ha_s : a ∈ s := Finset.mem_of_mem_erase ha
      have hta_le : t a ≤ t a₀ := hmax a ha_s
      have ha₀_in : a₀ ∈ s.filter (fun b => t a ≤ t b) :=
        Finset.mem_filter.mpr ⟨ha₀, hta_le⟩
      have hfilt_eq : s'.filter (fun b => t a ≤ t b) =
          (s.filter (fun b => t a ≤ t b)).erase a₀ := by
        ext x
        simp only [s', Finset.mem_filter, Finset.mem_erase]
        tauto
      have hcard_lt : (s'.filter (fun b => t a ≤ t b)).card + 1 =
          (s.filter (fun b => t a ≤ t b)).card := by
        rw [hfilt_eq, Finset.card_erase_add_one ha₀_in]
      have h := hall a ha_s
      omega
    obtain ⟨r', hr'_bounds, hr'_inj⟩ := ih s' (B - 1) hall' hs'_card
    refine ⟨fun x => if x = a₀ then B else r' x, ?_, ?_⟩
    · intro a ha
      by_cases h : a = a₀
      · subst h; simp only [↓reduceIte]; exact ⟨hta₀_lt, le_rfl⟩
      · simp only [h, ↓reduceIte]
        have ha' : a ∈ s' := Finset.mem_erase.mpr ⟨h, ha⟩
        have hb := hr'_bounds a ha'
        exact ⟨hb.1, by omega⟩
    · intro a ha b hb hne_ab
      by_cases ha0 : a = a₀
      · subst ha0
        have hb0 : b ≠ a := hne_ab.symm
        simp only [↓reduceIte, hb0]
        have hb' : b ∈ s' := Finset.mem_erase.mpr ⟨hb0, hb⟩
        have := (hr'_bounds b hb').2
        omega
      · by_cases hb0 : b = a₀
        · subst hb0
          simp only [ha0, ↓reduceIte]
          have ha' : a ∈ s' := Finset.mem_erase.mpr ⟨ha0, ha⟩
          have := (hr'_bounds a ha').2
          omega
        · simp only [ha0, hb0, ↓reduceIte]
          exact hr'_inj a (Finset.mem_erase.mpr ⟨ha0, ha⟩)
            b (Finset.mem_erase.mpr ⟨hb0, hb⟩) hne_ab

/-! ## Section 4: Heavy prefix, light/heavy helpers, and Lemmas 4.1–4.5 -/

/-- Prefix `d(m)` = product of the `k + 1` smallest prime factors of `m`. -/
def prefixD (k m : ℕ) : ℕ := (m.primeFactorsList.take (k + 1)).prod

/-- Odd-prime list `Q(d(m))` of the prefix of `m`. -/
def heavyQ (k m : ℕ) : List ℕ := (m.primeFactorsList.take (k + 1)).filter (· ≠ 2)

/-- Odd-prime list `Q(m)` of `m`. -/
def oddFactors (m : ℕ) : List ℕ := m.primeFactorsList.filter (· ≠ 2)

lemma oddFactors_eq_of_factor {v u : ℕ} (hodd : ¬ 2 ∣ u) (hu : 0 < u) :
    oddFactors (2 ^ v * u) = u.primeFactorsList := by
  unfold oddFactors
  rw [primeFactorsList_two_pow_mul_odd hodd hu, List.filter_append]
  have h1 : (List.replicate v 2).filter (· ≠ 2) = [] := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ]
  have h2 : u.primeFactorsList.filter (· ≠ 2) = u.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    rintro rfl
    exact hodd (Nat.dvd_of_mem_primeFactorsList hp)
  rw [h1, h2, List.nil_append]

lemma sigma_eq_listSigma_oddFactors {m : ℕ} (hm : 0 < m) :
    sigma m = listSigma (oddFactors m) := by
  rcases factor_two_pow_odd hm with ⟨v, u, rfl, hodd, hu⟩
  rw [oddFactors_eq_of_factor hodd hu]
  unfold sigma listSigma
  rw [primeFactorsList_two_pow_mul_odd hodd hu, List.map_append, List.sum_append]
  have h0 : (List.map iota (List.replicate v 2)).sum = 0 := listSigma_replicate_two v
  omega

lemma heavyQ_eq_of_factor {k v u : ℕ} (hodd : ¬ 2 ∣ u) (hu : 0 < u) (hvk : v < k) :
    heavyQ k (2 ^ v * u) = u.primeFactorsList.take (k + 1 - v) := by
  unfold heavyQ
  rw [primeFactorsList_two_pow_mul_odd hodd hu, List.take_append, List.length_replicate,
    List.take_of_length_le (by rw [List.length_replicate]; omega), List.filter_append]
  have h1 : (List.replicate v 2).filter (· ≠ 2) = [] := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ]
  have h2 : (u.primeFactorsList.take (k + 1 - v)).filter (· ≠ 2) =
      u.primeFactorsList.take (k + 1 - v) := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    rintro rfl
    exact hodd (Nat.dvd_of_mem_primeFactorsList (List.mem_of_mem_take hp))
  rw [h1, h2, List.nil_append]

lemma prefixD_eq_of_factor {k v u : ℕ} (hodd : ¬ 2 ∣ u) (hu : 0 < u) (hvk : v < k) :
    prefixD k (2 ^ v * u) = 2 ^ v * (heavyQ k (2 ^ v * u)).prod := by
  unfold prefixD
  rw [primeFactorsList_two_pow_mul_odd hodd hu, List.take_append, List.length_replicate,
    List.take_of_length_le (by rw [List.length_replicate]; omega), List.prod_append,
    List.prod_replicate, heavyQ_eq_of_factor hodd hu hvk]

lemma prefixD_dvd {k m : ℕ} (hm : 0 < m) : prefixD k m ∣ m := by
  unfold prefixD
  have hsplit := List.take_append_drop (k + 1) m.primeFactorsList
  have hprod := Nat.prod_primeFactorsList hm.ne'
  rw [← hsplit, List.prod_append] at hprod
  exact ⟨(m.primeFactorsList.drop (k + 1)).prod, hprod.symm⟩

lemma omega_prefixD {k m : ℕ} (_hm : 0 < m) (hΩ : k + 1 ≤ m.primeFactorsList.length) :
    (prefixD k m).primeFactorsList.length = k + 1 := by
  unfold prefixD
  set l := m.primeFactorsList.take (k + 1)
  have hpr : ∀ p ∈ l, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hp)
  have hperm := Nat.primeFactorsList_unique (l := l) rfl hpr
  rw [← hperm.length_eq]
  dsimp only [l]
  rw [List.length_take]
  omega

private lemma ite_of_true {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by split_ifs; rfl

private lemma ite_of_false {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by split_ifs; rfl

private lemma one_le_prod_of_pos (L : List ℕ) (h : ∀ a ∈ L, 0 < a) : 1 ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.prod_cons]
    have ha := h a (by simp)
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

/-- Key heavy-vertex structural lemma (Lemma 4.4 + Lemma 4.5 support). -/
lemma heavy_props {n k m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ n)
    (hnot2k : ¬ 2 ^ k ∣ m) (hΩ : k + 2 ≤ m.primeFactorsList.length) :
    let R : ℚ := (n : ℚ) / (2 : ℚ) ^ k
    let Q := heavyQ k m
    IsHeavyQ R Q ∧
    (∀ p ∈ m.primeFactorsList, (p : ℚ) ≤ R / (listV Q * (listMax Q : ℚ))) ∧
    ((m.primeFactorsList.take k).prod : ℚ) = (2 : ℚ) ^ k * listV Q ∧
    (∀ m' : ℕ, 0 < m' → ¬ 2 ^ k ∣ m' → k + 2 ≤ m'.primeFactorsList.length →
      heavyQ k m' = Q → prefixD k m' = prefixD k m) := by
  intro R Q
  rcases factor_two_pow_odd hm_pos with ⟨v, u, rfl, hodd, hu⟩
  have hvk : v < k := by
    by_contra h
    exact hnot2k ((two_pow_dvd_iff_of_odd hodd).mpr (by omega))
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hpf := primeFactorsList_two_pow_mul_odd (v := v) hodd hu
  have hΩ_u : k + 2 - v ≤ u.primeFactorsList.length := by
    have hlen : (2 ^ v * u).primeFactorsList.length = v + u.primeFactorsList.length := by
      rw [hpf, List.length_append, List.length_replicate]
    omega
  have hQ_eq : Q = u.primeFactorsList.take (k + 1 - v) := heavyQ_eq_of_factor hodd hu hvk
  have hQ_odd : IsOddPrimeList Q := by
    rw [hQ_eq]
    exact isOddPrimeList_take (isOddPrimeList_primeFactorsList_odd hodd) _
  have hQ_len : Q.length = k + 1 - v := by
    rw [hQ_eq, List.length_take]; omega
  have hQ_len2 : 2 ≤ Q.length := by omega
  have hQ_ne : Q ≠ [] := by intro h; simp [h] at hQ_len2
  -- Relate take k to dropLast of Q
  have htake_k : (2 ^ v * u).primeFactorsList.take k =
      List.replicate v 2 ++ Q.dropLast := by
    rw [hpf, List.take_append, List.length_replicate,
      List.take_of_length_le (by rw [List.length_replicate]; omega)]
    congr 1
    rw [hQ_eq, List.dropLast_eq_take, List.length_take, min_eq_left (by omega), List.take_take,
      min_eq_left (by omega)]
    congr 1
    omega
  have htake_k_prod : (((2 ^ v * u).primeFactorsList.take k).prod : ℚ) =
      (2 : ℚ) ^ k * listV Q := by
    rw [htake_k, List.prod_append, List.prod_replicate, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold listV listW
    have hdl_len : Q.dropLast.length = k - v := by rw [List.length_dropLast]; omega
    rw [hdl_len]
    have h2split : (2 : ℚ) ^ k = (2 : ℚ) ^ v * (2 : ℚ) ^ (k - v) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [h2split]
    have h2kv_ne : ((2 : ℚ) ^ (k - v)) ≠ 0 := by positivity
    field_simp
  -- Prefix product in Q
  have hpref_prod : (prefixD k (2 ^ v * u) : ℚ) = (2 : ℚ) ^ k * listV Q * (listMax Q : ℚ) := by
    rw [prefixD_eq_of_factor hodd hu hvk, prod_eq_dropLast_mul_max hQ_ne, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (2 : ℚ) ^ v * (Q.dropLast.prod : ℚ) = (2 : ℚ) ^ k * listV Q := by
      rw [← htake_k_prod, htake_k, List.prod_append, List.prod_replicate, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, h1]
  -- Remainder after k+1 factors
  set rem := (2 ^ v * u).primeFactorsList.drop (k + 1)
  have hrem_ne : rem ≠ [] := by
    intro h
    have hlen : rem.length = (2 ^ v * u).primeFactorsList.length - (k + 1) := List.length_drop
    rw [h] at hlen; simp at hlen; omega
  have hrem_ge : ∀ p ∈ rem, listMax Q ≤ p := by
    intro p hp
    have hsort := (Nat.primeFactorsList_sorted (2 ^ v * u)).pairwise
    rw [← List.take_append_drop (k + 1) (2 ^ v * u).primeFactorsList, List.pairwise_append] at hsort
    have hmax_mem : listMax Q ∈ (2 ^ v * u).primeFactorsList.take (k + 1) := by
      have h := listMax_mem hQ_ne
      exact (List.mem_filter.mp h).1
    exact hsort.2.2 _ hmax_mem p hp
  have hrem_prod_ge : listMax Q ≤ rem.prod := by
    cases hrc : rem with
    | nil => exact absurd hrc hrem_ne
    | cons r rs =>
      rw [List.prod_cons]
      have hr : listMax Q ≤ r := hrem_ge r (by rw [hrc]; simp)
      have hrs : 1 ≤ rs.prod := one_le_prod_of_pos rs (fun a ha => by
        have ha' : a ∈ rem := by rw [hrc]; exact List.mem_cons_of_mem _ ha
        exact (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_drop ha')).pos)
      nlinarith
  have hm_eq_pref_rem : 2 ^ v * u = prefixD k (2 ^ v * u) * rem.prod := by
    unfold prefixD
    rw [← List.prod_append, List.take_append_drop, Nat.prod_primeFactorsList hm_pos.ne']
  have hV_pos : 0 < listV Q := listV_pos hQ_odd
  have hP_pos : (0 : ℚ) < (listMax Q : ℚ) := by
    have hpr := (hQ_odd.2 (listMax Q) (listMax_mem hQ_ne)).1
    exact_mod_cast hpr.pos
  -- (1) IsHeavyQ R Q: listV Q * P^2 ≤ R
  have hVP2 : listV Q * (listMax Q : ℚ) ^ 2 ≤ R := by
    have hnat_le : prefixD k (2 ^ v * u) * listMax Q ≤ n := by
      calc prefixD k (2 ^ v * u) * listMax Q
          ≤ prefixD k (2 ^ v * u) * rem.prod := Nat.mul_le_mul_left _ hrem_prod_ge
        _ = 2 ^ v * u := hm_eq_pref_rem.symm
        _ ≤ n := hm_le
    have hq_le : (prefixD k (2 ^ v * u) : ℚ) * (listMax Q : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast hnat_le
    rw [hpref_prod] at hq_le
    dsimp only [R]
    rw [le_div_iff₀ h2k_pos]
    nlinarith
  -- (2) Every prime factor of m is ≤ R / (listV Q * listMax Q)
  have hprime_le : ∀ p ∈ (2 ^ v * u).primeFactorsList,
      (p : ℚ) ≤ R / (listV Q * (listMax Q : ℚ)) := by
    intro p hp
    have hdenom_pos : 0 < listV Q * (listMax Q : ℚ) := mul_pos hV_pos hP_pos
    rw [le_div_iff₀ hdenom_pos]
    rw [← List.take_append_drop (k + 1) (2 ^ v * u).primeFactorsList, List.mem_append] at hp
    rcases hp with hp_take | hp_rem
    · -- p is in take (k + 1), so either p = 2 or p ∈ Q; in both cases p ≤ listMax Q
      have hp_le_P : p ≤ listMax Q := by
        by_cases hp2 : p = 2
        · have h3 := (hQ_odd.2 (listMax Q) (listMax_mem hQ_ne)).2
          omega
        · have hmemQ : p ∈ Q := List.mem_filter.mpr ⟨hp_take, by simp [hp2]⟩
          exact le_listMax_of_mem hQ_odd.1 hmemQ
      have hpq : (p : ℚ) ≤ (listMax Q : ℚ) := by exact_mod_cast hp_le_P
      calc (p : ℚ) * (listV Q * (listMax Q : ℚ))
          ≤ (listMax Q : ℚ) * (listV Q * (listMax Q : ℚ)) :=
            mul_le_mul_of_nonneg_right hpq (le_of_lt hdenom_pos)
        _ = listV Q * (listMax Q : ℚ) ^ 2 := by ring
        _ ≤ R := hVP2
    · -- p is in rem, so p ≤ rem.prod
      have hp_le_rem : p ≤ rem.prod := by
        have hdvd : p ∣ rem.prod := List.dvd_prod hp_rem
        have hpos : 0 < rem.prod := by
          have := Nat.pos_of_mul_pos_left (hm_eq_pref_rem ▸ hm_pos)
          exact this
        exact Nat.le_of_dvd hpos hdvd
      have hnat_le : prefixD k (2 ^ v * u) * p ≤ n := by
        calc prefixD k (2 ^ v * u) * p
            ≤ prefixD k (2 ^ v * u) * rem.prod := Nat.mul_le_mul_left _ hp_le_rem
          _ = 2 ^ v * u := hm_eq_pref_rem.symm
          _ ≤ n := hm_le
      have hq_le : (prefixD k (2 ^ v * u) : ℚ) * (p : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast hnat_le
      rw [hpref_prod] at hq_le
      dsimp only [R]
      rw [le_div_iff₀ h2k_pos]
      nlinarith
  -- (4) heavyQ uniquely determines prefixD
  have huniq : ∀ m' : ℕ, 0 < m' → ¬ 2 ^ k ∣ m' → k + 2 ≤ m'.primeFactorsList.length →
      heavyQ k m' = Q → prefixD k m' = prefixD k (2 ^ v * u) := by
    intro m' hm'_pos hnot2k' hΩ' hQ'
    rcases factor_two_pow_odd hm'_pos with ⟨v', u', rfl, hodd', hu'⟩
    have hvk' : v' < k := by
      by_contra h
      exact hnot2k' ((two_pow_dvd_iff_of_odd hodd').mpr (by omega))
    have hpf' := primeFactorsList_two_pow_mul_odd (v := v') hodd' hu'
    have hΩ_u' : k + 2 - v' ≤ u'.primeFactorsList.length := by
      have hlen : (2 ^ v' * u').primeFactorsList.length = v' + u'.primeFactorsList.length := by
        rw [hpf', List.length_append, List.length_replicate]
      omega
    have hQ'_len : (heavyQ k (2 ^ v' * u')).length = k + 1 - v' := by
      rw [heavyQ_eq_of_factor hodd' hu' hvk', List.length_take]; omega
    have hv_eq : v' = v := by
      rw [hQ', hQ_len] at hQ'_len; omega
    rw [prefixD_eq_of_factor hodd' hu' hvk', prefixD_eq_of_factor hodd hu hvk, hQ', hv_eq]
  exact ⟨⟨hQ_odd, hQ_len2, hVP2⟩, hprime_le, htake_k_prod, huniq⟩

/-- Light-vertex structural lemma (Lemma 4.3 + Lemma 4.8(a)). -/
lemma light_props {n k m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ n)
    (hnot2k : ¬ 2 ^ k ∣ m) (hΩ : m.primeFactorsList.length = k + 1) :
    IsLightQ ((n : ℚ) / (2 : ℚ) ^ k) (oddFactors m) ∧
    2 ≤ sigma m := by
  rcases factor_two_pow_odd hm_pos with ⟨v, u, rfl, hodd, hu⟩
  have hvk : v < k := by
    by_contra h
    exact hnot2k ((two_pow_dvd_iff_of_odd hodd).mpr (by omega))
  have hpf := primeFactorsList_two_pow_mul_odd (v := v) hodd hu
  have hu_len : u.primeFactorsList.length = k + 1 - v := by
    have hlen : (2 ^ v * u).primeFactorsList.length = v + u.primeFactorsList.length := by
      rw [hpf, List.length_append, List.length_replicate]
    omega
  have hQ : oddFactors (2 ^ v * u) = u.primeFactorsList := oddFactors_eq_of_factor hodd hu
  have hoddL : IsOddPrimeList u.primeFactorsList := isOddPrimeList_primeFactorsList_odd hodd
  have hlen2 : 2 ≤ u.primeFactorsList.length := by omega
  have hw : listW u.primeFactorsList ≤ ((n : ℚ) / (2 : ℚ) ^ k) / 2 := by
    unfold listW
    rw [Nat.prod_primeFactorsList hu.ne', hu_len]
    have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have h2s_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1 - v) := by positivity
    have hpow : (2 : ℚ) ^ (k + 1 - v) * (2 : ℚ) ^ v = (2 : ℚ) ^ k * 2 := by
      rw [← pow_add, show k + 1 - v + v = k + 1 by omega, pow_succ]
    have hle_q : (2 : ℚ) ^ v * (u : ℚ) ≤ (n : ℚ) := by exact_mod_cast hm_le
    rw [div_div, div_le_div_iff₀ h2s_pos (mul_pos h2k_pos (by norm_num : (0 : ℚ) < 2))]
    nlinarith
  have hsig : 2 ≤ sigma (2 ^ v * u) := by
    rw [sigma_eq_listSigma_oddFactors hm_pos, hQ]
    have hge : ∀ L : List ℕ, IsOddPrimeList L → L.length ≤ listSigma L := by
      intro L hL
      induction L with
      | nil => simp [listSigma]
      | cons p ps ih =>
        rw [List.length_cons, listSigma, List.map_cons, List.sum_cons]
        have hp := hL.2 p (by simp)
        have h1 := iota_pos_of_odd_prime hp.1 hp.2
        have h2 : ps.length ≤ (ps.map iota).sum :=
          ih ⟨(List.pairwise_cons.mp hL.1).2, fun q hq => hL.2 q (List.mem_cons_of_mem _ hq)⟩
        omega
    exact le_trans hlen2 (hge u.primeFactorsList hoddL)
  exact ⟨⟨hQ ▸ hoddL, hQ ▸ hlen2, hQ ▸ hw⟩, hsig⟩

/-- Lemma 4.2(c): if `a ≥ 2` is composite and `a ≤ Rnat`, then `π(minFac a) ≤ π(√Rnat)`. -/
lemma primeCounting_minFac_le_sqrt_of_not_prime {a Rnat : ℕ} (ha2 : 2 ≤ a) (haR : a ≤ Rnat)
    (hcomp : ¬ a.Prime) :
    Nat.primeCounting a.minFac ≤ Nat.primeCounting (Nat.sqrt Rnat) := by
  apply Nat.monotone_primeCounting
  rw [Nat.le_sqrt]
  have hsq : a.minFac * a.minFac ≤ a := by
    have := Nat.minFac_sq_le_self (by omega) hcomp
    simpa [sq] using this
  exact le_trans hsq haR

/-- Helper: `Nat.floor ((n : ℚ) / (2 : ℚ) ^ k) = n / 2 ^ k`. -/
lemma floor_div_two_pow (n k : ℕ) :
    Nat.floor ((n : ℚ) / (2 : ℚ) ^ k) = n / 2 ^ k := by
  have h2k_pos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have h2k_q : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  constructor
  · rw [le_div_iff₀ h2k_q]
    have h1 : n / 2 ^ k * 2 ^ k ≤ n := Nat.div_mul_le_self n (2 ^ k)
    exact_mod_cast h1
  · rw [div_lt_iff₀ h2k_q]
    have h2 : n < (n / 2 ^ k + 1) * 2 ^ k := by
      have := Nat.lt_div_mul_add h2k_pos (a := n)
      linarith
    exact_mod_cast h2

/-! ## Section 5: Master Theorem 4.7 + Lemma 4.8 (`fourClass_upper_of_kfree`) -/

/-- The `k`-free four-class colouring theorem (Theorem 4.7 and Lemma 4.8).
For `R = n / 2^k ≥ 2`, suppose every `IsLightQ R Q` satisfies
`π(⌊√R⌋) + 1 + listSigma Q ≤ π(⌊R⌋)`. On heavy lists, `T` must bound the
conflicting light ranks, the core ranks and `π(⌊√R⌋)` from above and satisfy
Hall's condition on every finite subset of `IsHeavyQ R`. Under these hypotheses
the chromatic number of `graph n k` is at most `π(⌊R⌋) + 1`. -/
theorem fourClass_upper_of_kfree (n k : ℕ) (_hR2 : 2 * 2 ^ k ≤ n) (T : List ℕ → ℕ)
    (hlight : ∀ Q, IsLightQ ((n : ℚ) / (2 : ℚ) ^ k) Q →
      Nat.primeCounting (Nat.sqrt (n / 2 ^ k)) + 1 + listSigma Q ≤ Nat.primeCounting (n / 2 ^ k))
    (hT_light : ∀ Q_H, IsHeavyQ ((n : ℚ) / (2 : ℚ) ^ k) Q_H →
      ∀ Q_L, IsLightQ ((n : ℚ) / (2 : ℚ) ^ k) Q_L →
        (listMax Q_L : ℚ) ≤ ((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H →
        Nat.primeCounting (Nat.sqrt (n / 2 ^ k)) + 1 + listSigma Q_L ≤ T Q_H)
    (hT_core : ∀ Q_H, IsHeavyQ ((n : ℚ) / (2 : ℚ) ^ k) Q_H →
      Nat.primeCounting (Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H)) ≤ T Q_H)
    (hT_comp : ∀ Q_H, IsHeavyQ ((n : ℚ) / (2 : ℚ) ^ k) Q_H →
      Nat.primeCounting (Nat.sqrt (n / 2 ^ k)) ≤ T Q_H)
    (hHall : ∀ s : Finset (List ℕ), (∀ Q ∈ s, IsHeavyQ ((n : ℚ) / (2 : ℚ) ^ k) Q) →
      ∀ Q₀ ∈ s, (s.filter (fun Q => T Q₀ ≤ T Q)).card ≤
        Nat.primeCounting (n / 2 ^ k) - T Q₀) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  apply SimpleGraph.Colorable.chromaticNumber_le
  classical
  set R : ℚ := (n : ℚ) / (2 : ℚ) ^ k
  set Rnat : ℕ := n / 2 ^ k
  set B : ℕ := Nat.primeCounting Rnat
  set beta : ℕ := Nat.primeCounting (Nat.sqrt Rnat) + 1
  have h2k_pos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have h2k_q : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  -- Collect the finite set `sH` of heavy odd-prime lists actually realized by vertices in `Fin n`
  let isH : Fin n → Prop := fun x =>
    ¬ 2 ^ k ∣ (x.val + 1) ∧ k + 2 ≤ (x.val + 1).primeFactorsList.length
  let sH : Finset (List ℕ) :=
    (Finset.univ.filter (fun x : Fin n => isH x)).image (fun x => heavyQ k (x.val + 1))
  have hsH_valid : ∀ Q ∈ sH, IsHeavyQ R Q := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨x, hx, rfl⟩
    have hxH := (Finset.mem_filter.mp hx).2
    exact (heavy_props (Nat.succ_pos x.val) x.isLt hxH.1 hxH.2).1
  -- Apply Lemma 4.6 (rank reservation) to `sH`
  obtain ⟨rho, hrho_bounds, hrho_inj⟩ := rank_reservation sH B T (hHall sH hsH_valid)
  -- Define the four-class colour function `colVal : Fin n → ℕ`
  let colVal : Fin n → ℕ := fun x =>
    let m := x.val + 1
    if m.primeFactorsList.length ≤ k then 0
    else if 2 ^ k ∣ m then Nat.primeCounting (m / 2 ^ k).minFac
    else if m.primeFactorsList.length = k + 1 then beta + sigma m
    else rho (heavyQ k m)
  -- Helper: every `x` satisfies `colVal x ≤ B`
  have hcol_le : ∀ x : Fin n, colVal x ≤ B := by
    intro x
    set m := x.val + 1
    have hm_pos : 0 < m := Nat.succ_pos x.val
    have hm_le : m ≤ n := x.isLt
    dsimp only [colVal]
    by_cases hZ : m.primeFactorsList.length ≤ k
    · rw [ite_of_true hZ]; exact Nat.zero_le B
    · rw [ite_of_false hZ]
      by_cases hC : 2 ^ k ∣ m
      · rw [ite_of_true hC]
        have ha_pos : 0 < m / 2 ^ k := by
          rcases hC with ⟨a, ha⟩
          rw [ha, Nat.mul_div_cancel_left _ h2k_pos]
          exact Nat.pos_of_mul_pos_left (ha ▸ hm_pos)
        have ha_le : m / 2 ^ k ≤ Rnat := Nat.div_le_div_right hm_le
        exact Nat.monotone_primeCounting (le_trans (Nat.minFac_le ha_pos) ha_le)
      · rw [ite_of_false hC]
        by_cases hL : m.primeFactorsList.length = k + 1
        · rw [ite_of_true hL]
          have hlp := light_props hm_pos hm_le hC hL
          rw [sigma_eq_listSigma_oddFactors hm_pos]
          exact hlight (oddFactors m) hlp.1
        · rw [ite_of_false hL]
          have hΩH : k + 2 ≤ m.primeFactorsList.length := by omega
          have hmem : heavyQ k m ∈ sH :=
            Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hC, hΩH⟩, rfl⟩
          exact (hrho_bounds _ hmem).2
  -- Helper: `colVal x ≥ 1` whenever `x ∉ Z`
  have hcol_pos : ∀ x : Fin n, ¬ (x.val + 1).primeFactorsList.length ≤ k → 1 ≤ colVal x := by
    intro x hnotZ
    set m := x.val + 1
    have hm_pos : 0 < m := Nat.succ_pos x.val
    have hm_le : m ≤ n := x.isLt
    dsimp only [colVal]
    rw [ite_of_false hnotZ]
    by_cases hC : 2 ^ k ∣ m
    · rw [ite_of_true hC]
      rcases hC with ⟨a, ha⟩
      have ha_eq : m / 2 ^ k = a := by rw [ha, Nat.mul_div_cancel_left _ h2k_pos]
      have ha_ne1 : a ≠ 1 := by
        rintro rfl
        rw [mul_one] at ha
        rw [ha, omega_two_pow] at hnotZ
        exact hnotZ le_rfl
      have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hm_pos)
      rw [ha_eq]
      exact primeCounting_pos_of_prime (Nat.minFac_prime ha_ne1)
    · rw [ite_of_false hC]
      by_cases hL : m.primeFactorsList.length = k + 1
      · rw [ite_of_true hL]; omega
      · rw [ite_of_false hL]
        have hΩH : k + 2 ≤ m.primeFactorsList.length := by omega
        have hmem : heavyQ k m ∈ sH :=
          Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hC, hΩH⟩, rfl⟩
        have hb : T (heavyQ k m) < rho (heavyQ k m) := (hrho_bounds _ hmem).1
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hb)
  -- Helper for C-L conflict (Lemma 4.3(c)): if `x ∈ C` and `y ∈ L` are adjacent, `colVal x < colVal y`
  have hCL_lt : ∀ x y : Fin n,
      ¬ (x.val + 1).primeFactorsList.length ≤ k → 2 ^ k ∣ (x.val + 1) →
      ¬ 2 ^ k ∣ (y.val + 1) → (y.val + 1).primeFactorsList.length = k + 1 →
      (graph n k).Adj x y → colVal x < colVal y := by
    intro x y hxZ hxC hyC hyL hadj
    set mx := x.val + 1
    set my := y.val + 1
    have hmx_pos : 0 < mx := Nat.succ_pos x.val
    have hmy_pos : 0 < my := Nat.succ_pos y.val
    have hcx : colVal x = Nat.primeCounting (mx / 2 ^ k).minFac := by
      dsimp only [colVal]; rw [ite_of_false hxZ, ite_of_true hxC]
    have hcy : colVal y = beta + sigma my := by
      dsimp only [colVal]
      have hyZ : ¬ my.primeFactorsList.length ≤ k := by omega
      rw [ite_of_false hyZ, ite_of_false hyC, ite_of_true hyL]
    rw [hcx, hcy]
    rcases hxC with ⟨a, ha⟩
    have ha_eq : mx / 2 ^ k = a := by rw [ha, Nat.mul_div_cancel_left _ h2k_pos]
    rw [ha_eq]
    have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hmx_pos)
    have ha_ne1 : a ≠ 1 := by
      rintro rfl; rw [mul_one] at ha; rw [ha, omega_two_pow] at hxZ; exact hxZ le_rfl
    have ha_ge2 : 2 ≤ a := by omega
    have ha_le : a ≤ Rnat := by
      rw [← ha_eq]; exact Nat.div_le_div_right x.isLt
    by_cases hap : a.Prime
    · -- a is prime
      rw [Nat.Prime.minFac_eq hap]
      by_cases ha2 : a = 2
      · -- a = 2 is impossible since ¬ 2^k ∣ my
        exfalso
        subst ha2
        have hmx2 : mx = 2 ^ (k + 1) := by rw [ha, pow_succ]
        have hg_dvd_pow : Nat.gcd mx my ∣ 2 ^ (k + 1) := hmx2 ▸ Nat.gcd_dvd_left mx my
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_pow with ⟨j, hj_le, hj_eq⟩
        have hjk : j = k := by
          have h := hadj.2
          rw [hj_eq, omega_two_pow] at h
          exact h
        rw [hjk] at hj_eq
        exact hyC (hj_eq ▸ Nat.gcd_dvd_right mx my)
      · -- a is an odd prime p
        have ha_odd : 3 ≤ a := by have := hap.two_le; omega
        -- Prove a ∣ my
        have ha_dvd_my : a ∣ my := by
          by_contra hndvd
          have hcop : Nat.Coprime a my := (hap.coprime_iff_not_dvd).mpr hndvd
          have hgcd_eq : Nat.gcd (2 ^ k * a) my = Nat.gcd (2 ^ k) my := by
            rw [Nat.mul_comm]
            exact hcop.gcd_mul_left_cancel (2 ^ k)
          have hg_dvd_2k : Nat.gcd mx my ∣ 2 ^ k := by
            rw [ha, hgcd_eq]; exact Nat.gcd_dvd_left _ _
          rcases (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_2k with ⟨j, hj_le, hj_eq⟩
          have hjk : j = k := by
            have h := hadj.2; rw [hj_eq, omega_two_pow] at h; exact h
          rw [hjk] at hj_eq
          exact hyC (hj_eq ▸ Nat.gcd_dvd_right mx my)
        -- Since my has ≥ 2 odd prime factors and a ∣ my, σ(my) ≥ ι(a) + 1
        rcases ha_dvd_my with ⟨c, hmy_eq⟩
        have hc_pos : 0 < c := Nat.pos_of_mul_pos_left (hmy_eq ▸ hmy_pos)
        have hsig_eq : sigma my = iota a + sigma c := by
          rw [hmy_eq, sigma_mul hap.ne_zero hc_pos.ne', sigma_prime hap]
        -- c must have an odd prime factor (otherwise my = 2^v * a with v < k so Ω(my) ≤ k)
        have hsig_c : 1 ≤ sigma c := by
          rcases factor_two_pow_odd hc_pos with ⟨v, u, rfl, hodd_u, hu_pos⟩
          have hmy_fac : my = 2 ^ v * (a * u) := by rw [hmy_eq]; ring
          have ha_not2 : ¬ 2 ∣ a := by
            intro h2a
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hap).mp h2a
            omega
          have hau_odd : ¬ 2 ∣ a * u := by
            intro h2au
            rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2au with h | h
            · exact ha_not2 h
            · exact hodd_u h
          have hvk : v < k := by
            by_contra h
            exact hyC (hmy_fac ▸ (two_pow_dvd_iff_of_odd hau_odd).mpr (by omega))
          have hu_ne1 : u ≠ 1 := by
            rintro rfl
            rw [mul_one] at hmy_fac
            have hΩ_my : my.primeFactorsList.length = v + 1 := by
              rw [hmy_fac, omega_mul (pow_pos (by decide : 0 < 2) v).ne' hap.ne_zero,
                omega_two_pow, omega_prime hap]
            omega
          have hq_pr : u.minFac.Prime := Nat.minFac_prime hu_ne1
          have hq_dvd : u.minFac ∣ u := Nat.minFac_dvd u
          have hq_odd : 3 ≤ u.minFac := by
            have h2 := hq_pr.two_le
            have hne2 : u.minFac ≠ 2 := by
              rintro h2'; rw [h2'] at hq_dvd; exact hodd_u hq_dvd
            omega
          rcases hq_dvd with ⟨u', hu'⟩
          have hu'_pos : 0 < u' := Nat.pos_of_mul_pos_left (hu' ▸ hu_pos)
          have hsig_u : 1 ≤ sigma u := by
            rw [hu', sigma_mul hq_pr.ne_zero hu'_pos.ne', sigma_prime hq_pr]
            have := iota_pos_of_odd_prime hq_pr hq_odd
            omega
          rw [sigma_mul (pow_pos (by decide : 0 < 2) v).ne' hu_pos.ne']
          omega
        have hia := iota_add_one hap
        have hbeta_pos : 1 ≤ beta := by omega
        omega
    · -- a is composite: col(x) ≤ beta - 1 < beta + sigma(y)
      have hcomp_le := primeCounting_minFac_le_sqrt_of_not_prime ha_ge2 ha_le hap
      have hlp := light_props hmy_pos y.isLt hyC hyL
      have := hlp.2
      omega
  -- Helper for H-vs-(C ∪ L) conflict (Lemma 4.5 + Theorem 4.7):
  -- if `x ∈ H` and `y ∈ C ∪ L` are adjacent, `colVal y < colVal x`
  have hH_gt : ∀ x y : Fin n,
      ¬ 2 ^ k ∣ (x.val + 1) → k + 2 ≤ (x.val + 1).primeFactorsList.length →
      ¬ (y.val + 1).primeFactorsList.length ≤ k →
      (2 ^ k ∣ (y.val + 1) ∨ (y.val + 1).primeFactorsList.length = k + 1) →
      (graph n k).Adj x y → colVal y < colVal x := by
    intro x y hxC hxH hyZ hyCL hadj
    set mx := x.val + 1
    set my := y.val + 1
    have hmx_pos : 0 < mx := Nat.succ_pos x.val
    have hmy_pos : 0 < my := Nat.succ_pos y.val
    set Q := heavyQ k mx
    have hhp := heavy_props hmx_pos x.isLt hxC hxH
    have hQH : IsHeavyQ R Q := hhp.1
    have hprime_le := hhp.2.1
    have htake_k := hhp.2.2.1
    have hV_pos : 0 < listV Q := listV_pos hQH.1
    have hP_ge3 : 3 ≤ listMax Q := by
      have hne : Q ≠ [] := by intro h; have := hQH.2.1; simp [h] at this
      exact (hQH.1.2 (listMax Q) (listMax_mem hne)).2
    have hmemH : Q ∈ sH :=
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxC, hxH⟩, rfl⟩
    have hcx : colVal x = rho Q := by
      dsimp only [colVal]
      have hxZ : ¬ mx.primeFactorsList.length ≤ k := by omega
      have hxL : mx.primeFactorsList.length ≠ k + 1 := by omega
      rw [ite_of_false hxZ, ite_of_false hxC, ite_of_false hxL]
    have hT_lt_rho : T Q < rho Q := (hrho_bounds Q hmemH).1
    rw [hcx]
    -- Show `colVal y ≤ T Q`
    suffices hle : colVal y ≤ T Q by omega
    by_cases hyC : 2 ^ k ∣ my
    · -- y ∈ C (Lemma 4.5(b))
      have hcy : colVal y = Nat.primeCounting (my / 2 ^ k).minFac := by
        dsimp only [colVal]; rw [ite_of_false hyZ, ite_of_true hyC]
      rw [hcy]
      rcases hyC with ⟨a, ha⟩
      have ha_eq : my / 2 ^ k = a := by rw [ha, Nat.mul_div_cancel_left _ h2k_pos]
      rw [ha_eq]
      have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hmy_pos)
      have ha_ne1 : a ≠ 1 := by
        rintro rfl; rw [mul_one] at ha; rw [ha, omega_two_pow] at hyZ; exact hyZ le_rfl
      have ha_ge2 : 2 ≤ a := by omega
      have ha_le : a ≤ Rnat := by rw [← ha_eq]; exact Nat.div_le_div_right y.isLt
      by_cases hap : a.Prime
      · rw [Nat.Prime.minFac_eq hap]
        by_cases ha2 : a = 2
        · exfalso
          subst ha2
          have hmy2 : my = 2 ^ (k + 1) := by rw [ha, pow_succ]
          have hg_dvd : Nat.gcd mx my ∣ 2 ^ (k + 1) := hmy2 ▸ Nat.gcd_dvd_right mx my
          rcases (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd with ⟨j, _, hj_eq⟩
          have hjk : j = k := by have h := hadj.2; rw [hj_eq, omega_two_pow] at h; exact h
          rw [hjk] at hj_eq
          exact hxC (hj_eq ▸ Nat.gcd_dvd_left mx my)
        · have ha_dvd_mx : a ∣ mx := by
            by_contra hndvd
            have hcop : Nat.Coprime a mx := (hap.coprime_iff_not_dvd).mpr hndvd
            have hgcd_eq : Nat.gcd mx (2 ^ k * a) = Nat.gcd mx (2 ^ k) := by
              rw [Nat.gcd_comm, Nat.mul_comm, hcop.gcd_mul_left_cancel (2 ^ k), Nat.gcd_comm]
            have hg_dvd_2k : Nat.gcd mx my ∣ 2 ^ k := by
              rw [ha, hgcd_eq]; exact Nat.gcd_dvd_right _ _
            rcases (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_2k with ⟨j, _, hj_eq⟩
            have hjk : j = k := by have h := hadj.2; rw [hj_eq, omega_two_pow] at h; exact h
            rw [hjk] at hj_eq
            exact hxC (hj_eq ▸ Nat.gcd_dvd_left mx my)
          have ha_mem : a ∈ mx.primeFactorsList :=
            (Nat.mem_primeFactorsList hmx_pos.ne').mpr ⟨hap, ha_dvd_mx⟩
          have ha_bound : (a : ℚ) ≤ R / (listV Q * (listMax Q : ℚ)) := hprime_le a ha_mem
          have hP_ge1 : (1 : ℚ) ≤ (listMax Q : ℚ) := by exact_mod_cast (by omega : 1 ≤ listMax Q)
          have ha_le_RV : (a : ℚ) ≤ R / listV Q := by
            have hR_nonneg : (0 : ℚ) ≤ R := by positivity
            calc (a : ℚ) ≤ R / (listV Q * (listMax Q : ℚ)) := ha_bound
              _ ≤ R / (listV Q * 1) := by
                apply div_le_div_of_nonneg_left hR_nonneg (by positivity)
                exact mul_le_mul_of_nonneg_left hP_ge1 (le_of_lt hV_pos)
              _ = R / listV Q := by rw [mul_one]
          have ha_le_floor : a ≤ Nat.floor (R / listV Q) := Nat.le_floor ha_le_RV
          exact le_trans (Nat.monotone_primeCounting ha_le_floor) (hT_core Q hQH)
      · exact le_trans (primeCounting_minFac_le_sqrt_of_not_prime ha_ge2 ha_le hap) (hT_comp Q hQH)
    · -- y ∈ L (Lemma 4.5(a))
      have hyL : my.primeFactorsList.length = k + 1 := hyCL.resolve_left hyC
      have hcy : colVal y = beta + sigma my := by
        dsimp only [colVal]; rw [ite_of_false hyZ, ite_of_false hyC, ite_of_true hyL]
      rw [hcy, sigma_eq_listSigma_oddFactors hmy_pos]
      have hlp := light_props hmy_pos y.isLt hyC hyL
      apply hT_light Q hQH (oddFactors my) hlp.1
      -- Show every prime factor of my is ≤ R / listV Q, hence listMax (oddFactors my) ≤ R / listV Q
      set g := Nat.gcd mx my
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left my hmx_pos
      have hg_dvd_mx : g ∣ mx := Nat.gcd_dvd_left mx my
      have hg_dvd_my : g ∣ my := Nat.gcd_dvd_right mx my
      have hg_ge : (2 : ℚ) ^ k * listV Q ≤ (g : ℚ) := by
        rw [← htake_k]
        exact_mod_cast prod_take_primeFactorsList_le_of_dvd hmx_pos hg_dvd_mx hadj.2
      rcases hg_dvd_my with ⟨r, hmy_gr⟩
      have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hmy_gr ▸ hmy_pos)
      have hr_om : r.primeFactorsList.length = 1 := by
        have h := omega_mul hg_pos.ne' hr_pos.ne'
        rw [← hmy_gr, hyL, hadj.2] at h
        omega
      have hr_prime : r.Prime := by
        have hr_ne1 : r ≠ 1 := by
          rintro rfl; rw [omega_one] at hr_om; omega
        have hmp := Nat.minFac_prime hr_ne1
        have hmdvd := Nat.minFac_dvd r
        have heq := eq_of_dvd_of_omega_eq hmdvd hr_pos.ne' (by rw [omega_prime hmp, hr_om])
        rwa [← heq]
      have hr_le : (r : ℚ) ≤ R / listV Q := by
        have hgr_le : (g : ℚ) * (r : ℚ) ≤ (n : ℚ) := by
          rw [← Nat.cast_mul, ← hmy_gr]; exact_mod_cast y.isLt
        have h1 : (2 : ℚ) ^ k * listV Q * (r : ℚ) ≤ (n : ℚ) := by
          calc (2 : ℚ) ^ k * listV Q * (r : ℚ)
              ≤ (g : ℚ) * (r : ℚ) := mul_le_mul_of_nonneg_right hg_ge (Nat.cast_nonneg r)
            _ ≤ (n : ℚ) := hgr_le
        dsimp only [R]
        rw [le_div_iff₀ hV_pos, le_div_iff₀ h2k_q]
        linarith
      -- listMax (oddFactors my) is a prime factor of my = g * r, so it divides g or equals r
      have hQL_ne : oddFactors my ≠ [] := by
        intro h; have := hlp.1.2.1; simp [h] at this
      set p := listMax (oddFactors my)
      have hp_mem : p ∈ my.primeFactorsList := (List.mem_filter.mp (listMax_mem hQL_ne)).1
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
      have hp_dvd : p ∣ g * r := hmy_gr ▸ Nat.dvd_of_mem_primeFactorsList hp_mem
      rcases (hp_pr.dvd_mul).mp hp_dvd with hp_g | hp_r
      · have hp_mx : p ∈ mx.primeFactorsList :=
          (Nat.mem_primeFactorsList hmx_pos.ne').mpr ⟨hp_pr, dvd_trans hp_g hg_dvd_mx⟩
        have hp_b := hprime_le p hp_mx
        have hP_ge1 : (1 : ℚ) ≤ (listMax Q : ℚ) := by exact_mod_cast (by omega : 1 ≤ listMax Q)
        have hR_nonneg : (0 : ℚ) ≤ R := by positivity
        calc (p : ℚ) ≤ R / (listV Q * (listMax Q : ℚ)) := hp_b
          _ ≤ R / (listV Q * 1) := by
            apply div_le_div_of_nonneg_left hR_nonneg (by positivity)
            exact mul_le_mul_of_nonneg_left hP_ge1 (le_of_lt hV_pos)
          _ = R / listV Q := by rw [mul_one]
      · have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp_pr hr_prime).mp hp_r
        rw [hpr_eq]
        exact hr_le
  -- Construct the proper `(B + 1)`-colouring of `graph n k`
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨colVal x, Nat.lt_succ_of_le (hcol_le x)⟩) ?_⟩
  intro x y hadj heq_fin
  have heq : colVal x = colVal y := congrArg Fin.val heq_fin
  set mx := x.val + 1
  set my := y.val + 1
  have hmx_pos : 0 < mx := Nat.succ_pos x.val
  have hmy_pos : 0 < my := Nat.succ_pos y.val
  have hne_m : mx ≠ my := by intro h; exact hadj.1 (Fin.ext (by omega))
  by_cases hxZ : mx.primeFactorsList.length ≤ k
  · by_cases hyZ : my.primeFactorsList.length ≤ k
    · -- Z–Z (Lemma 4.1)
      have hgcd_k : (Nat.gcd mx my).primeFactorsList.length = k := hadj.2
      have hgx : Nat.gcd mx my = mx :=
        eq_of_dvd_of_omega_eq (Nat.gcd_dvd_left mx my) hmx_pos.ne'
          (by have := omega_dvd_le (Nat.gcd_dvd_left mx my) hmx_pos.ne'; omega)
      have hgy : Nat.gcd mx my = my :=
        eq_of_dvd_of_omega_eq (Nat.gcd_dvd_right mx my) hmy_pos.ne'
          (by have := omega_dvd_le (Nat.gcd_dvd_right mx my) hmy_pos.ne'; omega)
      exact hne_m (hgx.symm.trans hgy)
    · -- Z vs non-Z: 0 vs ≥ 1
      have hcx0 : colVal x = 0 := by dsimp only [colVal]; rw [ite_of_true hxZ]
      have hcy1 : 1 ≤ colVal y := hcol_pos y hyZ
      omega
  · by_cases hyZ : my.primeFactorsList.length ≤ k
    · -- non-Z vs Z
      have hcy0 : colVal y = 0 := by dsimp only [colVal]; rw [ite_of_true hyZ]
      have hcx1 : 1 ≤ colVal x := hcol_pos x hxZ
      omega
    · -- Both non-Z: split by C / L / H
      by_cases hxC : 2 ^ k ∣ mx
      · by_cases hyC : 2 ^ k ∣ my
        · -- C–C (Lemma 4.2(a))
          have hcx : colVal x = Nat.primeCounting (mx / 2 ^ k).minFac := by
            dsimp only [colVal]; rw [ite_of_false hxZ, ite_of_true hxC]
          have hcy : colVal y = Nat.primeCounting (my / 2 ^ k).minFac := by
            dsimp only [colVal]; rw [ite_of_false hyZ, ite_of_true hyC]
          rw [hcx, hcy] at heq
          rcases hxC with ⟨ax, hax⟩
          rcases hyC with ⟨ay, hay⟩
          have hax_eq : mx / 2 ^ k = ax := by rw [hax, Nat.mul_div_cancel_left _ h2k_pos]
          have hay_eq : my / 2 ^ k = ay := by rw [hay, Nat.mul_div_cancel_left _ h2k_pos]
          rw [hax_eq, hay_eq] at heq
          have hax_ne1 : ax ≠ 1 := by
            rintro rfl; rw [mul_one] at hax; rw [hax, omega_two_pow] at hxZ; exact hxZ le_rfl
          have hay_ne1 : ay ≠ 1 := by
            rintro rfl; rw [mul_one] at hay; rw [hay, omega_two_pow] at hyZ; exact hyZ le_rfl
          have hpx := Nat.minFac_prime hax_ne1
          have hpy := Nat.minFac_prime hay_ne1
          have hp_eq : ax.minFac = ay.minFac := primeCounting_inj_on_primes hpx hpy heq
          set p := ax.minFac
          have hp_dvd_ax : p ∣ ax := Nat.minFac_dvd ax
          have hp_dvd_ay : p ∣ ay := hp_eq ▸ Nat.minFac_dvd ay
          have hdvd_g : 2 ^ k * p ∣ Nat.gcd mx my := by
            rw [hax, hay, Nat.gcd_mul_left]
            exact Nat.mul_dvd_mul_left (2 ^ k) (Nat.dvd_gcd hp_dvd_ax hp_dvd_ay)
          have hle_om : (2 ^ k * p).primeFactorsList.length ≤ (Nat.gcd mx my).primeFactorsList.length :=
            omega_dvd_le hdvd_g (Nat.gcd_pos_of_pos_left my hmx_pos).ne'
          rw [omega_mul h2k_pos.ne' hpx.ne_zero, omega_two_pow, omega_prime hpx, hadj.2] at hle_om
          omega
        · by_cases hyL : my.primeFactorsList.length = k + 1
          · -- C–L (Lemma 4.3(c))
            have hlt := hCL_lt x y hxZ hxC hyC hyL hadj
            omega
          · -- C–H (Lemma 4.5(b))
            have hyH : k + 2 ≤ my.primeFactorsList.length := by omega
            have hlt := hH_gt y x hyC hyH hxZ (Or.inl hxC) hadj.symm
            omega
      · by_cases hxL : mx.primeFactorsList.length = k + 1
        · by_cases hyC : 2 ^ k ∣ my
          · -- L–C (Lemma 4.3(c))
            have hlt := hCL_lt y x hyZ hyC hxC hxL hadj.symm
            omega
          · by_cases hyL : my.primeFactorsList.length = k + 1
            · -- L–L (Lemma 4.3(b))
              have hcx : colVal x = beta + sigma mx := by
                dsimp only [colVal]; rw [ite_of_false hxZ, ite_of_false hxC, ite_of_true hxL]
              have hcy : colVal y = beta + sigma my := by
                dsimp only [colVal]; rw [ite_of_false hyZ, ite_of_false hyC, ite_of_true hyL]
              rw [hcx, hcy] at heq
              have hsig_eq : sigma mx = sigma my := by omega
              set g := Nat.gcd mx my
              have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left my hmx_pos
              rcases Nat.gcd_dvd_left mx my with ⟨px, hmx_eq⟩
              rcases Nat.gcd_dvd_right mx my with ⟨py, hmy_eq⟩
              have hpx_pos : 0 < px := Nat.pos_of_mul_pos_left (hmx_eq ▸ hmx_pos)
              have hpy_pos : 0 < py := Nat.pos_of_mul_pos_left (hmy_eq ▸ hmy_pos)
              have hpx_om : px.primeFactorsList.length = 1 := by
                have h := omega_mul hg_pos.ne' hpx_pos.ne'
                rw [← hmx_eq, hxL, hadj.2] at h; omega
              have hpy_om : py.primeFactorsList.length = 1 := by
                have h := omega_mul hg_pos.ne' hpy_pos.ne'
                rw [← hmy_eq, hyL, hadj.2] at h; omega
              have hpx_pr : px.Prime := by
                have hne1 : px ≠ 1 := by rintro rfl; rw [omega_one] at hpx_om; omega
                have hmp := Nat.minFac_prime hne1
                have heq1 := eq_of_dvd_of_omega_eq (Nat.minFac_dvd px) hpx_pos.ne'
                  (by rw [omega_prime hmp, hpx_om])
                rwa [← heq1]
              have hpy_pr : py.Prime := by
                have hne1 : py ≠ 1 := by rintro rfl; rw [omega_one] at hpy_om; omega
                have hmp := Nat.minFac_prime hne1
                have heq1 := eq_of_dvd_of_omega_eq (Nat.minFac_dvd py) hpy_pos.ne'
                  (by rw [omega_prime hmp, hpy_om])
                rwa [← heq1]
              have hsig_x : sigma mx = sigma g + iota px := by
                rw [hmx_eq, sigma_mul hg_pos.ne' hpx_pos.ne', sigma_prime hpx_pr]
              have hsig_y : sigma my = sigma g + iota py := by
                rw [hmy_eq, sigma_mul hg_pos.ne' hpy_pos.ne', sigma_prime hpy_pr]
              rw [hsig_x, hsig_y] at hsig_eq
              have hpeq : px = py := iota_inj_on_primes hpx_pr hpy_pr (by omega)
              exact hne_m (hmx_eq.trans (by rw [hpeq]; exact hmy_eq.symm))
            · -- L–H (Lemma 4.5(a))
              have hyH : k + 2 ≤ my.primeFactorsList.length := by omega
              have hlt := hH_gt y x hyC hyH hxZ (Or.inr hxL) hadj.symm
              omega
        · -- x ∈ H
          have hxH : k + 2 ≤ mx.primeFactorsList.length := by omega
          by_cases hyC : 2 ^ k ∣ my
          · -- H–C
            have hlt := hH_gt x y hxC hxH hyZ (Or.inl hyC) hadj
            omega
          · by_cases hyL : my.primeFactorsList.length = k + 1
            · -- H–L
              have hlt := hH_gt x y hxC hxH hyZ (Or.inr hyL) hadj
              omega
            · -- H–H (Lemma 4.4(d) + ρ injective)
              have hyH : k + 2 ≤ my.primeFactorsList.length := by omega
              have hcx : colVal x = rho (heavyQ k mx) := by
                dsimp only [colVal]; rw [ite_of_false hxZ, ite_of_false hxC, ite_of_false hxL]
              have hcy : colVal y = rho (heavyQ k my) := by
                dsimp only [colVal]; rw [ite_of_false hyZ, ite_of_false hyC, ite_of_false hyL]
              rw [hcx, hcy] at heq
              have hx_mem : heavyQ k mx ∈ sH :=
                Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxC, hxH⟩, rfl⟩
              have hy_mem : heavyQ k my ∈ sH :=
                Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyC, hyH⟩, rfl⟩
              have hQ_eq : heavyQ k mx = heavyQ k my := by
                by_contra hneQ
                exact hrho_inj _ hx_mem _ hy_mem hneQ heq
              have hpref_eq : prefixD k my = prefixD k mx :=
                (heavy_props hmx_pos x.isLt hxC hxH).2.2.2 my hmy_pos hyC hyH hQ_eq.symm
              have hdvd_g : prefixD k mx ∣ Nat.gcd mx my :=
                Nat.dvd_gcd (prefixD_dvd hmx_pos) (hpref_eq ▸ prefixD_dvd hmy_pos)
              have hle_om : (prefixD k mx).primeFactorsList.length ≤
                  (Nat.gcd mx my).primeFactorsList.length :=
                omega_dvd_le hdvd_g (Nat.gcd_pos_of_pos_left my hmx_pos).ne'
              rw [omega_prefixD hmx_pos (by omega), hadj.2] at hle_om
              omega

end GcdOmegaGraphChromaticNumber
