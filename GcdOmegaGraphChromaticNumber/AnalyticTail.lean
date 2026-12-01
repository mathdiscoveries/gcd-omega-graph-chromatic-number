/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.AnalyticTailCerts
public import GcdOmegaGraphChromaticNumber.Chebyshev
public import GcdOmegaGraphChromaticNumber.FourClass
public import GcdOmegaGraphChromaticNumber.HistCheck
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Section 8: Unified Analytic Tail (`n / 2^k ≥ 2^{48}`)

100% pure-kernel, zero-integral, zero-`tsum`, zero-external-hypothesis proof of
`χ(G(n, k)) ≤ π(⌊n / 2^k⌋) + 1` for all `n, k` with `(n : ℚ) / 2^k ≥ 2^{48}`.

Architecture:
1. Finite Rankin trick via `Finset.prod_sum` + finite geometric sums (zero `tsum`)
2. Dyadic analytic bounds above `D0 = 524,288`:
   - `F1(⌊y⌋) ≤ (8 / 10000) * (log y)^5` (C = 5 dyadic step via `Chebyshev`)
   - `tail1Fin ⌊T⌋ ⌊U⌋ ≤ (4 / 1000) * (log (2*T))^4 / T`
   - `F34(⌊T⌋) ≤ exp (23 + (26 / 10) * T^{1/4})`
3. Four-regime cutoff dispatch (`L = log R ≥ 33.27`):
   - `[33.27, 40]` and `[40, 60]`: `T = 2000`
   - `[60, 220]`: `T = 10000`
   - `[220, 1500]`: `T = D0 = 524,288`
   - `[1500, ∞)`: `T = ⌊L^2⌋₊`
4. Unified two-threshold `fourClass_upper_of_kfree` (`G = ⌊0.816 R/L⌋`, `C = ⌊0.317 R/L⌋`).

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.AnalyticTail

open GcdOmegaGraphChromaticNumber.PrimeSieve
open GcdOmegaGraphChromaticNumber.Chebyshev
open GcdOmegaGraphChromaticNumber.HistCheck

/-! ## Section 1: Elementary helpers and finite Rankin trick (zero `tsum`) -/

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hps hga

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hne : r ≠ 1 := ne_of_lt hr1
  rw [geom_sum_eq hne]
  have hrew : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [← neg_sub (1 : ℝ) (r ^ n), ← neg_sub (1 : ℝ) r, neg_div_neg_eq]
  rw [hrew, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (le_of_lt h1r)

private lemma listW_rpow_neg_eq_prod_count {P : ℕ} {α : ℝ} :
    ∀ (S : List ℕ), IsOddPrimeList S → (∀ p ∈ S, p ≤ P) →
      ((listW S : ℚ) : ℝ) ^ (-α) =
        ∏ p ∈ oddPrimesLe P, (((2 : ℝ) / (p : ℝ)) ^ α) ^ (S.count p) := by
  intro S
  induction S with
  | nil =>
    intro _ _
    simp [listW]
  | cons q qs ih =>
    intro hS hle
    have hq_odd := hS.2 q (by simp)
    have hq_le : q ≤ P := hle q (by simp)
    have hq_mem : q ∈ oddPrimesLe P := by
      simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq_odd.2, hq_le⟩, hq_odd.1⟩
    have hqs : IsOddPrimeList qs :=
      ⟨(List.pairwise_cons.mp hS.1).2, fun p hp => hS.2 p (List.mem_cons_of_mem _ hp)⟩
    have hqs_le : ∀ p ∈ qs, p ≤ P := fun p hp => hle p (List.mem_cons_of_mem _ hp)
    have hw_cons : ((listW (q :: qs) : ℚ) : ℝ) = ((q : ℝ) / 2) * ((listW qs : ℚ) : ℝ) := by
      unfold listW
      simp only [List.prod_cons, List.length_cons, pow_succ', Nat.cast_mul, Rat.cast_div,
        Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
      ring
    have hw_qs_pos : (0 : ℝ) < ((listW qs : ℚ) : ℝ) := by
      have := listW_pos qs (fun p hp => (hqs.2 p hp).1.pos)
      exact_mod_cast this
    have hq_pos : (0 : ℝ) < (q : ℝ) / 2 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_odd.2
      linarith
    rw [hw_cons, Real.mul_rpow (le_of_lt hq_pos) (le_of_lt hw_qs_pos), ih hqs hqs_le]
    have hq_inv : ((q : ℝ) / 2) ^ (-α) = ((2 : ℝ) / (q : ℝ)) ^ α := by
      rw [Real.rpow_neg (le_of_lt hq_pos), ← Real.inv_rpow (le_of_lt hq_pos), inv_div]
    rw [hq_inv]
    have hprod_step : ∏ p ∈ oddPrimesLe P, (((2 : ℝ) / (p : ℝ)) ^ α) ^ ((q :: qs).count p) =
        ((2 : ℝ) / (q : ℝ)) ^ α *
          ∏ p ∈ oddPrimesLe P, (((2 : ℝ) / (p : ℝ)) ^ α) ^ (qs.count p) := by
      rw [← Finset.mul_prod_erase _ _ hq_mem, ← Finset.mul_prod_erase _ _ hq_mem]
      rw [List.count_cons_self, pow_succ', mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro p hp
      have hne : p ≠ q := (Finset.mem_erase.mp hp).1
      rw [List.count_cons_of_ne (Ne.symm hne)]
    exact hprod_step.symm

/-- Finite Rankin trick: for `α > 0`, odd prime `P`, `X > 0`, and any finite set `A` of
nonempty `P`-smooth odd-prime lists with `listW S ≤ X`,
`|A| ≤ X^α * (∏_{3 ≤ p ≤ P} (1 - (2/p)^α)⁻¹ - 1)`. -/
private lemma rankin_odd_prime_lists {α X : ℝ} (hα : 0 < α) (hX : 0 < X) (P : ℕ)
    (A : Finset (List ℕ))
    (hA : ∀ S ∈ A, IsOddPrimeList S ∧ S ≠ [] ∧ (∀ p ∈ S, p ≤ P) ∧ ((listW S : ℚ) : ℝ) ≤ X) :
    (A.card : ℝ) ≤ X ^ α * (∏ p ∈ oddPrimesLe P, (1 - ((2 : ℝ) / (p : ℝ)) ^ α)⁻¹ - 1) := by
  -- Step 1: `|A| ≤ X^α * ∑_{S ∈ A} (listW S)^{-α}`
  have h1 : (A.card : ℝ) ≤ X ^ α * ∑ S ∈ A, ((listW S : ℚ) : ℝ) ^ (-α) := by
    rw [Finset.mul_sum]
    calc (A.card : ℝ) = ∑ _S ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ A, X ^ α * ((listW S : ℚ) : ℝ) ^ (-α) := by
          apply Finset.sum_le_sum
          intro S hS
          obtain ⟨hodd, _, _, hWle⟩ := hA S hS
          have hWpos : (0 : ℝ) < ((listW S : ℚ) : ℝ) := by
            exact_mod_cast listW_pos S (fun p hp => (hodd.2 p hp).1.pos)
          have hpow : ((listW S : ℚ) : ℝ) ^ α ≤ X ^ α :=
            Real.rpow_le_rpow (le_of_lt hWpos) hWle (le_of_lt hα)
          rw [Real.rpow_neg (le_of_lt hWpos), ← div_eq_mul_inv,
            one_le_div (Real.rpow_pos_of_pos hWpos α)]
          exact hpow
  -- Step 2: `1 + ∑_{S ∈ A} (listW S)^{-α} ≤ ∏_{p ∈ oddPrimesLe P} (1 - (2/p)^α)⁻¹`
  set M := A.sup List.length + 1
  set Pset := oddPrimesLe P
  let term : (Pset → Fin (M + 1)) → ℝ :=
    fun f => ∏ p : Pset, (((2 : ℝ) / (p.val : ℝ)) ^ α) ^ (f p).val
  have hterm_nn : ∀ f, 0 ≤ term f := fun f =>
    Finset.prod_nonneg (fun p _ => pow_nonneg (Real.rpow_nonneg (by positivity) α) _)
  let f₀ : Pset → Fin (M + 1) := fun _ => ⟨0, Nat.succ_pos M⟩
  have hf₀_val : term f₀ = 1 := by simp [term, f₀]
  let enc : List ℕ → (Pset → Fin (M + 1)) := fun S p =>
    if h : S.count p.val < M + 1 then ⟨S.count p.val, h⟩ else ⟨0, Nat.succ_pos M⟩
  have henc_val : ∀ S ∈ A, ∀ p : Pset, (enc S p).val = S.count p.val := by
    intro S hS p
    have hle : S.count p.val ≤ S.length := List.count_le_length
    have hsup : S.length ≤ A.sup List.length := Finset.le_sup hS
    have hlt : S.count p.val < M + 1 := by dsimp only [M]; omega
    simp only [enc, hlt, ↓reduceDIte]
  have henc_ne0 : ∀ S ∈ A, enc S ≠ f₀ := by
    intro S hS heq
    obtain ⟨hodd, hne, hleP, _⟩ := hA S hS
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil S hne
    have hp₀_mem : p₀ ∈ Pset := by
      simp only [Pset, oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨(hodd.2 p₀ hp₀).2, hleP p₀ hp₀⟩, (hodd.2 p₀ hp₀).1⟩
    have h0 := congrArg Fin.val (congrFun heq ⟨p₀, hp₀_mem⟩)
    rw [henc_val S hS ⟨p₀, hp₀_mem⟩] at h0
    have hpos : 0 < S.count p₀ := List.count_pos_iff.mpr hp₀
    simp only [f₀] at h0
    omega
  have henc_inj : Set.InjOn enc (A : Set (List ℕ)) := by
    intro S₁ h₁ S₂ h₂ heq
    obtain ⟨hodd₁, _, hle₁, _⟩ := hA S₁ h₁
    obtain ⟨hodd₂, _, hle₂, _⟩ := hA S₂ h₂
    have hperm : S₁.Perm S₂ := by
      rw [List.perm_iff_count]
      intro p
      by_cases hp : p ∈ Pset
      · have h := congrArg Fin.val (congrFun heq ⟨p, hp⟩)
        rw [henc_val S₁ h₁ ⟨p, hp⟩, henc_val S₂ h₂ ⟨p, hp⟩] at h
        exact h
      · have hn1 : p ∉ S₁ := fun hm => hp (by
          simp only [Pset, oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨(hodd₁.2 p hm).2, hle₁ p hm⟩, (hodd₁.2 p hm).1⟩)
        have hn2 : p ∉ S₂ := fun hm => hp (by
          simp only [Pset, oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨(hodd₂.2 p hm).2, hle₂ p hm⟩, (hodd₂.2 p hm).1⟩)
        rw [List.count_eq_zero.mpr hn1, List.count_eq_zero.mpr hn2]
    exact eq_of_perm_of_pairwise_le hperm hodd₁.1 hodd₂.1
  have hsum_enc : ∑ S ∈ A, ((listW S : ℚ) : ℝ) ^ (-α) = ∑ f ∈ A.image enc, term f := by
    rw [Finset.sum_image henc_inj]
    apply Finset.sum_congr rfl
    intro S hS
    obtain ⟨hodd, _, hleP, _⟩ := hA S hS
    rw [listW_rpow_neg_eq_prod_count S hodd hleP]
    dsimp only [term]
    rw [← Finset.prod_coe_sort Pset (fun p => (((2 : ℝ) / (p : ℝ)) ^ α) ^ (S.count p))]
    apply Finset.prod_congr rfl
    intro p _
    rw [henc_val S hS p]
  have hf₀_not_mem : f₀ ∉ A.image enc := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨S, hS, heq⟩
    exact henc_ne0 S hS heq
  have hsum_le_univ : 1 + ∑ S ∈ A, ((listW S : ℚ) : ℝ) ^ (-α) ≤ ∑ f : Pset → Fin (M + 1), term f := by
    rw [hsum_enc, ← hf₀_val, ← Finset.sum_insert hf₀_not_mem]
    exact Finset.sum_le_univ_sum_of_nonneg hterm_nn
  have huniv_eq : ∑ f : Pset → Fin (M + 1), term f =
      ∏ p : Pset, ∑ k : Fin (M + 1), (((2 : ℝ) / (p.val : ℝ)) ^ α) ^ k.val := by
    exact (Fintype.prod_sum (fun (p : Pset) (k : Fin (M + 1)) =>
      (((2 : ℝ) / (p.val : ℝ)) ^ α) ^ k.val)).symm
  have hprod_le : ∏ p : Pset, ∑ k : Fin (M + 1), (((2 : ℝ) / (p.val : ℝ)) ^ α) ^ k.val ≤
      ∏ p ∈ Pset, (1 - ((2 : ℝ) / (p : ℝ)) ^ α)⁻¹ := by
    rw [← Finset.prod_coe_sort Pset (fun p => (1 - ((2 : ℝ) / (p : ℝ)) ^ α)⁻¹)]
    apply real_prod_le_prod
    · intro p _; exact Finset.sum_nonneg (fun k _ => pow_nonneg (Real.rpow_nonneg (by positivity) α) _)
    · intro p _
      have hp3 : 3 ≤ p.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp p.property).1).1
      have hp_r : (3 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp3
      have h2p_lt : (2 : ℝ) / (p.val : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hr_lt : ((2 : ℝ) / (p.val : ℝ)) ^ α < 1 :=
        Real.rpow_lt_one (by positivity) h2p_lt hα
      rw [Fin.sum_univ_eq_sum_range (fun k => (((2 : ℝ) / (p.val : ℝ)) ^ α) ^ k)]
      exact geom_sum_le_inv (Real.rpow_nonneg (by positivity) α) hr_lt (M + 1)
  have h2 : ∑ S ∈ A, ((listW S : ℚ) : ℝ) ^ (-α) ≤
      ∏ p ∈ Pset, (1 - ((2 : ℝ) / (p : ℝ)) ^ α)⁻¹ - 1 := by
    linarith [hsum_le_univ, huniv_eq, hprod_le]
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (le_of_lt hX) α))

/-- Split heavy count at any cutoff `T ≥ 3`:
`|s| ≤ R^{3/4} * S34 T + R * tail1Fin T (max T ⌊√R⌋₊)`. -/
theorem card_heavy_le_rankin_split {R : ℚ} (hR : (4 : ℚ) ≤ R) (s : Finset (List ℕ))
    (hs : ∀ Q ∈ s, IsHeavyQ R Q) (T : ℕ) (hT : 3 ≤ T) :
    (s.card : ℝ) ≤
      (R : ℝ) ^ ((3 : ℝ) / 4) * S34 T +
      (R : ℝ) * tail1Fin T (max T ⌊Real.sqrt (R : ℝ)⌋₊) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show (0 : ℚ) < R by linarith)
  set U := max T ⌊Real.sqrt (R : ℝ)⌋₊
  have hP_le_U : ∀ Q ∈ s, listMax Q ≤ U := by
    intro Q hQ
    have hQH := hs Q hQ
    have hVge : (3 / 2 : ℚ) ≤ listV Q := listV_ge_three_halves hQH.1 hQH.2.1
    have hP2 : (listMax Q : ℚ) ^ 2 ≤ R := by
      have h1 : (3 / 2 : ℚ) * (listMax Q : ℚ) ^ 2 ≤ listV Q * (listMax Q : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right hVge (sq_nonneg _)
      linarith [hQH.2.2]
    have hP2_r : ((listMax Q : ℕ) : ℝ) ^ 2 ≤ (R : ℝ) := by exact_mod_cast hP2
    have hP_le_sq : (listMax Q : ℝ) ≤ Real.sqrt (R : ℝ) :=
      Real.le_sqrt_of_sq_le hP2_r
    exact le_trans (Nat.le_floor hP_le_sq) (le_max_right T _)
  -- Partition `s` by `P = listMax Q` into `oddPrimesLe U`
  have hpart : s.card = ∑ P ∈ oddPrimesLe U, (s.filter (fun Q => listMax Q = P)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext Q
      simp only [Finset.mem_biUnion, oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hQ
        have hQH := hs Q hQ
        have hne : Q ≠ [] := by intro h; have := hQH.2.1; simp [h] at this
        have hPm := hQH.1.2 (listMax Q) (listMax_mem hne)
        exact ⟨listMax Q, ⟨⟨hPm.2, hP_le_U Q hQ⟩, hPm.1⟩, hQ, rfl⟩
      · rintro ⟨_, _, hQ, _⟩; exact hQ
    · intro P₁ _ P₂ _ hne
      simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro Q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Split `oddPrimesLe U` into `oddPrimesLe T` and `(Finset.Ioc T U).filter Nat.Prime`
  have hU_ge_T : T ≤ U := le_max_left T _
  have hdisj : Disjoint (oddPrimesLe T) ((Finset.Ioc T U).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hunion : oddPrimesLe U = oddPrimesLe T ∪ (Finset.Ioc T U).filter Nat.Prime := by
    ext p
    simp only [oddPrimesLe, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h3, hU⟩, hp⟩
      by_cases hT' : p ≤ T
      · exact Or.inl ⟨⟨h3, hT'⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hU⟩, hp⟩
    · rintro (⟨⟨h3, hT'⟩, hp⟩ | ⟨⟨hT', hU⟩, hp⟩)
      · exact ⟨⟨h3, le_trans hT' hU_ge_T⟩, hp⟩
      · exact ⟨⟨by omega, hU⟩, hp⟩
  rw [hpart, hunion, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  -- Helper: fiber `(s.filter (listMax = P)).card = ((s.filter (listMax = P)).image dropLast).card`
  have hfib_card : ∀ P : ℕ,
      (s.filter (fun Q => listMax Q = P)).card =
      ((s.filter (fun Q => listMax Q = P)).image List.dropLast).card := by
    intro P
    symm
    apply Finset.card_image_of_injOn
    intro Q₁ h₁ Q₂ h₂ heq
    have h1s := (Finset.mem_filter.mp h₁).1
    have h2s := (Finset.mem_filter.mp h₂).1
    have h1P := (Finset.mem_filter.mp h₁).2
    have h2P := (Finset.mem_filter.mp h₂).2
    have h1ne : Q₁ ≠ [] := by intro h; have := (hs Q₁ h1s).2.1; simp [h] at this
    have h2ne : Q₂ ≠ [] := by intro h; have := (hs Q₂ h2s).2.1; simp [h] at this
    rw [← List.dropLast_append_getLast h1ne, ← List.dropLast_append_getLast h2ne,
      heq, ← listMax_eq_getLast h1ne, ← listMax_eq_getLast h2ne, h1P, h2P]
  have hfib_valid : ∀ P : ℕ, 3 ≤ P →
      ∀ S ∈ (s.filter (fun Q => listMax Q = P)).image List.dropLast,
        IsOddPrimeList S ∧ S ≠ [] ∧ (∀ p ∈ S, p ≤ P) ∧ ((listW S : ℚ) : ℝ) ≤ (R : ℝ) / (P : ℝ) ^ 2 := by
    intro P hP3 S hS
    rcases Finset.mem_image.mp hS with ⟨Q, hQ, rfl⟩
    have hQs := (Finset.mem_filter.mp hQ).1
    have hQP := (Finset.mem_filter.mp hQ).2
    have hQH := hs Q hQs
    refine ⟨isOddPrimeList_dropLast hQH.1, ?_, ?_, ?_⟩
    · intro h; have := congrArg List.length h; rw [List.length_dropLast, List.length_nil] at this
      have := hQH.2.1; omega
    · intro p hp
      rw [← hQP]
      exact le_listMax_of_mem hQH.1.1 (List.dropLast_sublist Q |>.subset hp)
    · have hle := hQH.2.2
      rw [hQP] at hle
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
      have hle_r : ((listV Q : ℚ) : ℝ) * (P : ℝ) ^ 2 ≤ (R : ℝ) := by exact_mod_cast hle
      rw [le_div_iff₀ (sq_pos_of_pos hP_pos)]
      exact hle_r
  apply add_le_add
  · -- Small `P ≤ T`: Rankin with `α = 3 / 4`
    unfold S34
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro P hP
    have hP3 : 3 ≤ P := (Finset.mem_Icc.mp (Finset.mem_filter.mp hP).1).1
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    rw [hfib_card P]
    have hrank := rankin_odd_prime_lists (α := (3 : ℝ) / 4) (X := (R : ℝ) / (P : ℝ) ^ 2)
      (by norm_num) (by positivity) P _ (hfib_valid P hP3)
    have hrpow : ((R : ℝ) / (P : ℝ) ^ 2) ^ ((3 : ℝ) / 4) =
        (R : ℝ) ^ ((3 : ℝ) / 4) / (P : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow (le_of_lt hR_pos) (sq_nonneg _),
        ← Real.rpow_natCast (P : ℝ) 2, ← Real.rpow_mul (le_of_lt hP_pos)]
      norm_num
    rw [hrpow] at hrank
    have hF : (∏ p ∈ oddPrimesLe P, (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹) = F34 P := rfl
    rw [hF] at hrank
    linarith [show (R : ℝ) ^ ((3 : ℝ) / 4) / (P : ℝ) ^ ((3 : ℝ) / 2) * (F34 P - 1) =
      (R : ℝ) ^ ((3 : ℝ) / 4) * ((F34 P - 1) / (P : ℝ) ^ ((3 : ℝ) / 2)) by ring]
  · -- Large `T < P ≤ U`: Rankin with `α = 1`
    unfold tail1Fin
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro P hP
    have hP3 : 3 ≤ P := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hP).1).1; omega
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    rw [hfib_card P]
    have hrank := rankin_odd_prime_lists (α := 1) (X := (R : ℝ) / (P : ℝ) ^ 2)
      (by norm_num) (by positivity) P _ (hfib_valid P hP3)
    simp only [Real.rpow_one] at hrank
    have hF1 : (∏ p ∈ oddPrimesLe P, (1 - (2 : ℝ) / (p : ℝ))⁻¹) = F1 P := by
      unfold F1
      apply Finset.prod_congr rfl
      intro p hp
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      field_simp
    rw [hF1] at hrank
    have hle1 : F1 P - 1 ≤ F1 P := by linarith
    have hstep : (R : ℝ) / (P : ℝ) ^ 2 * (F1 P - 1) ≤ (R : ℝ) * (F1 P / (P : ℝ) ^ 2) := by
      have : (R : ℝ) * (F1 P / (P : ℝ) ^ 2) = (R : ℝ) / (P : ℝ) ^ 2 * F1 P := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hle1 (by positivity)
    exact le_trans hrank hstep

/-! ## Section 2: Zero-integral dyadic analytic bounds above `D0 = 524,288` -/

/-- Dyadic prime count in `(⌊X⌋, ⌊2X⌋]` for `X ≥ D0 = 524,288`. -/
private lemma card_primes_dyadic {X : ℝ} (hX : (D0 : ℝ) ≤ X) :
    (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card : ℝ) ≤
      (162 / 100 : ℝ) * X / Real.log (2 * X) := by
  have hX_pos : 0 < X := lt_of_lt_of_le (by unfold D0; norm_num) hX
  have hX524 : (524288 : ℝ) ≤ X := by unfold D0 at hX; exact hX
  have h2X524 : (524288 : ℝ) ≤ 2 * X := by linarith
  have hfl_le : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  rw [card_primes_Ioc ⌊X⌋₊ ⌊2 * X⌋₊ hfl_le]
  have hpc_le : Nat.primeCounting ⌊X⌋₊ ≤ Nat.primeCounting ⌊2 * X⌋₊ :=
    Nat.monotone_primeCounting hfl_le
  rw [Nat.cast_sub hpc_le]
  have hup := pi_upper_524288 h2X524
  have hlo := pi_lower_524288 hX524
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog_le : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX_pos (by linarith)
  have hlo2 : (916 / 1000 : ℝ) * X / Real.log (2 * X) ≤ (916 / 1000 : ℝ) * X / Real.log X :=
    div_le_div_of_nonneg_left (by positivity) hlogX_pos hlog_le
  have hdiff : (1268 / 1000 : ℝ) * (2 * X) / Real.log (2 * X) -
      (916 / 1000 : ℝ) * X / Real.log (2 * X) = (162 / 100 : ℝ) * X / Real.log (2 * X) := by ring
  linarith

/-- Elementary log-ratio lower bound: for `0 < a ≤ b`, `(b - a) / b ≤ log (b / a)`. -/
private lemma sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  rw [Real.log_div hb.ne' ha.ne']
  have h1 : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
  linarith

/-- Dyadic `C = 5` step for `F1`: `F1 ⌊2X⌋₊ ≤ F1 ⌊X⌋₊ * (log(2X) / log X)^5` for `X ≥ D0`. -/
private lemma F1_dyadic_step {X : ℝ} (hX : (D0 : ℝ) ≤ X) :
    F1 ⌊2 * X⌋₊ ≤ F1 ⌊X⌋₊ * (Real.log (2 * X) / Real.log X) ^ 5 := by
  have hX524 : (524288 : ℝ) ≤ X := by unfold D0 at hX; exact hX
  have hX_pos : 0 < X := by linarith
  have hfl_ge2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl_le : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  rw [F1_split hfl_ge2 hfl_le]
  apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (F1_ge_one _))
  -- Each factor `p / (p - 2) = 1 + 2 / (p - 2) ≤ exp (2 / (p - 2)) ≤ exp (2.00001 / X)`
  have hprod_le : ∏ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 2) ≤
      Real.exp ((((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card : ℝ) * ((200001 / 100000 : ℝ) / X)) := by
    calc ∏ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 2)
        ≤ ∏ _p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime,
            Real.exp ((200001 / 100000 : ℝ) / X) := by
          apply real_prod_le_prod
          · intro p hp
            have hpa := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpa : ⌊X⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have hp_gt_X : X < (p : ℝ) := (Nat.floor_lt (le_of_lt hX_pos)).mp hpa
            have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
            have heq : (p : ℝ) / ((p : ℝ) - 2) = 2 / ((p : ℝ) - 2) + 1 := by
              field_simp [hp2_pos.ne']; ring
            have hfrac : 2 / ((p : ℝ) - 2) ≤ (200001 / 100000 : ℝ) / X := by
              rw [div_le_div_iff₀ hp2_pos hX_pos]; nlinarith
            calc (p : ℝ) / ((p : ℝ) - 2) = 2 / ((p : ℝ) - 2) + 1 := heq
              _ ≤ Real.exp (2 / ((p : ℝ) - 2)) := Real.add_one_le_exp _
              _ ≤ Real.exp ((200001 / 100000 : ℝ) / X) := Real.exp_le_exp.mpr hfrac
      _ = (Real.exp ((200001 / 100000 : ℝ) / X)) ^ ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card := by
          rw [Finset.prod_const]
      _ = Real.exp _ := by rw [← Real.exp_nat_mul]
  -- Compare exponent to `5 * log (log(2X) / log X)`
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hlog2X_eq : Real.log (2 * X) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) hX_pos.ne'
  have hlog_ratio : Real.log 2 / Real.log (2 * X) ≤ Real.log (Real.log (2 * X) / Real.log X) := by
    have h := sub_div_le_log_div hlogX_pos (Real.log_le_log hX_pos (by linarith : X ≤ 2 * X))
    have hnum : Real.log (2 * X) - Real.log X = Real.log 2 := by linarith [hlog2X_eq]
    rwa [hnum] at h
  have hl2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hexp_le : (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card : ℝ) *
        ((200001 / 100000 : ℝ) / X) ≤
      5 * Real.log (Real.log (2 * X) / Real.log X) := by
    have h1 := mul_le_mul_of_nonneg_right (card_primes_dyadic hX)
      (by positivity : (0 : ℝ) ≤ (200001 / 100000 : ℝ) / X)
    have h2 : (162 / 100 : ℝ) * X / Real.log (2 * X) * ((200001 / 100000 : ℝ) / X) =
        (162 * 200001 / 10000000 : ℝ) / Real.log (2 * X) := by
      field_simp [hX_pos.ne', hlog2X_pos.ne']; ring
    rw [h2] at h1
    have h3 : (162 * 200001 / 10000000 : ℝ) / Real.log (2 * X) ≤ 5 * (Real.log 2 / Real.log (2 * X)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hl2_gt]) (le_of_lt hlog2X_pos)
    linarith [mul_le_mul_of_nonneg_left hlog_ratio (by norm_num : (0 : ℝ) ≤ 5)]
  calc ∏ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 2)
      ≤ Real.exp (5 * Real.log (Real.log (2 * X) / Real.log X)) :=
        le_trans hprod_le (Real.exp_le_exp.mpr hexp_le)
    _ = (Real.log (2 * X) / Real.log X) ^ 5 := by
        rw [show (5 : ℝ) * Real.log (Real.log (2 * X) / Real.log X) =
            ((5 : ℕ) : ℝ) * Real.log (Real.log (2 * X) / Real.log X) by norm_num,
          Real.exp_nat_mul, Real.exp_log (div_pos hlog2X_pos hlogX_pos)]

/-- Global upper bound `F1 ⌊y⌋₊ ≤ (8 / 10000) * (log y)^5` for ALL `y ≥ D0 = 524,288`. -/
theorem F1_upper_all {y : ℝ} (hy : (D0 : ℝ) ≤ y) :
    F1 ⌊y⌋₊ ≤ (8 / 10000 : ℝ) * (Real.log y) ^ 5 := by
  have hD0_pos : (0 : ℝ) < (D0 : ℝ) := by unfold D0; norm_num
  have hlogD0_gt : (13.16 : ℝ) < Real.log (D0 : ℝ) := by
    have hD0_eq : (D0 : ℝ) = (2 : ℝ) ^ (19 : ℕ) := by unfold D0; norm_num
    rw [hD0_eq, Real.log_pow]
    have := Real.log_two_gt_d9
    norm_num at *; linarith
  have hlogD0_pos : 0 < Real.log (D0 : ℝ) := by linarith
  -- Induction on dyadic powers `2^m * D0`
  have hdyad : ∀ m : ℕ, F1 (2 ^ m * D0) ≤ F1 D0 * (Real.log ((2 : ℝ) ^ m * (D0 : ℝ)) / Real.log (D0 : ℝ)) ^ 5 := by
    intro m
    induction m with
    | zero => simp [div_self hlogD0_pos.ne']
    | succ m ih =>
      have hX_ge : (D0 : ℝ) ≤ (2 : ℝ) ^ m * (D0 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      have hstep := F1_dyadic_step hX_ge
      have hfl1 : ⌊(2 : ℝ) ^ m * (D0 : ℝ)⌋₊ = 2 ^ m * D0 := by
        have : (2 : ℝ) ^ m * (D0 : ℝ) = ((2 ^ m * D0 : ℕ) : ℝ) := by push_cast; rfl
        rw [this, Nat.floor_natCast]
      have hfl2 : ⌊2 * ((2 : ℝ) ^ m * (D0 : ℝ))⌋₊ = 2 ^ (m + 1) * D0 := by
        have : 2 * ((2 : ℝ) ^ m * (D0 : ℝ)) = ((2 ^ (m + 1) * D0 : ℕ) : ℝ) := by
          push_cast; rw [pow_succ']; ring
        rw [this, Nat.floor_natCast]
      rw [hfl1, hfl2] at hstep
      have hlog_m_pos : 0 < Real.log ((2 : ℝ) ^ m * (D0 : ℝ)) :=
        lt_of_lt_of_le hlogD0_pos (Real.log_le_log hD0_pos hX_ge)
      have hmul : F1 D0 * (Real.log ((2 : ℝ) ^ m * (D0 : ℝ)) / Real.log (D0 : ℝ)) ^ 5 *
          (Real.log (2 * ((2 : ℝ) ^ m * (D0 : ℝ))) / Real.log ((2 : ℝ) ^ m * (D0 : ℝ))) ^ 5 =
          F1 D0 * (Real.log ((2 : ℝ) ^ (m + 1) * (D0 : ℝ)) / Real.log (D0 : ℝ)) ^ 5 := by
        rw [show (2 : ℝ) ^ (m + 1) * (D0 : ℝ) = 2 * ((2 : ℝ) ^ m * (D0 : ℝ)) by rw [pow_succ']; ring]
        rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀' hlog_m_pos.ne']
      have hlog_m1_pos : 0 < Real.log (2 * ((2 : ℝ) ^ m * (D0 : ℝ))) :=
        lt_of_lt_of_le hlog_m_pos (Real.log_le_log (by positivity) (by linarith))
      calc F1 (2 ^ (m + 1) * D0)
          ≤ F1 (2 ^ m * D0) * (Real.log (2 * ((2 : ℝ) ^ m * (D0 : ℝ))) / Real.log ((2 : ℝ) ^ m * (D0 : ℝ))) ^ 5 := hstep
        _ ≤ F1 D0 * (Real.log ((2 : ℝ) ^ m * (D0 : ℝ)) / Real.log (D0 : ℝ)) ^ 5 *
              (Real.log (2 * ((2 : ℝ) ^ m * (D0 : ℝ))) / Real.log ((2 : ℝ) ^ m * (D0 : ℝ))) ^ 5 :=
            mul_le_mul_of_nonneg_right ih (pow_nonneg (div_nonneg (le_of_lt hlog_m1_pos) (le_of_lt hlog_m_pos)) 5)
        _ = F1 D0 * (Real.log ((2 : ℝ) ^ (m + 1) * (D0 : ℝ)) / Real.log (D0 : ℝ)) ^ 5 := hmul
  -- Pick `m := Nat.log 2 (⌊y⌋₊ / D0)` so `2^m * D0 ≤ y < 2^(m+1) * D0`
  have hy_pos : 0 < y := lt_of_lt_of_le hD0_pos hy
  have hq_pos : 1 ≤ ⌊y⌋₊ / D0 :=
    (Nat.le_div_iff_mul_le (by unfold D0; decide)).mpr (by simpa using Nat.le_floor hy)
  set m := Nat.log 2 (⌊y⌋₊ / D0)
  have hm_lo : 2 ^ m * D0 ≤ ⌊y⌋₊ := by
    have h1 : 2 ^ m ≤ ⌊y⌋₊ / D0 := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ m * D0 ≤ (⌊y⌋₊ / D0) * D0 := Nat.mul_le_mul_right D0 h1
      _ ≤ ⌊y⌋₊ := Nat.div_mul_le_self ⌊y⌋₊ D0
  have hm_hi : ⌊y⌋₊ < 2 ^ (m + 1) * D0 := by
    have h1 : ⌊y⌋₊ / D0 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (⌊y⌋₊ / D0)
    have h2 := Nat.lt_div_mul_add (a := ⌊y⌋₊) (by unfold D0; decide : 0 < D0)
    have h3 : (⌊y⌋₊ / D0 + 1) * D0 ≤ 2 ^ (m + 1) * D0 := Nat.mul_le_mul_right D0 h1
    nlinarith
  have h2m_le_2y : (2 : ℝ) ^ (m + 1) * (D0 : ℝ) ≤ 2 * y := by
    have h1 : (2 : ℝ) ^ m * (D0 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hm_lo
    have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_of_lt hy_pos)
    rw [pow_succ']; linarith
  have hlog_y : Real.log (D0 : ℝ) ≤ Real.log y := Real.log_le_log hD0_pos hy
  have hlog_y_pos : 0 < Real.log y := lt_of_lt_of_le hlogD0_pos hlog_y
  have hlog_2y : Real.log (2 * y) ≤ (19 / 18 : ℝ) * Real.log y := by
    rw [Real.log_mul (by norm_num) hy_pos.ne']
    have hl2 : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  have hF1_D0 : F1 D0 ≤ 225 := analytic_finite_bounds.2.2.1
  have hlog_m1_pos : 0 < Real.log ((2 : ℝ) ^ (m + 1) * (D0 : ℝ)) :=
    lt_of_lt_of_le hlogD0_pos (Real.log_le_log hD0_pos
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num); nlinarith))
  calc F1 ⌊y⌋₊
      ≤ F1 (2 ^ (m + 1) * D0) := F1_mono (le_of_lt hm_hi)
    _ ≤ F1 D0 * (Real.log ((2 : ℝ) ^ (m + 1) * (D0 : ℝ)) / Real.log (D0 : ℝ)) ^ 5 := hdyad (m + 1)
    _ ≤ 225 * (((19 / 18 : ℝ) * Real.log y) / 13.16) ^ 5 := by
        have h1 : Real.log ((2 : ℝ) ^ (m + 1) * (D0 : ℝ)) ≤ (19 / 18 : ℝ) * Real.log y :=
          le_trans (Real.log_le_log (by positivity) h2m_le_2y) hlog_2y
        have h2 : Real.log ((2 : ℝ) ^ (m + 1) * (D0 : ℝ)) / Real.log (D0 : ℝ) ≤
            ((19 / 18 : ℝ) * Real.log y) / 13.16 :=
          div_le_div₀ (by linarith) h1 (by norm_num) (le_of_lt hlogD0_gt)
        exact mul_le_mul hF1_D0
          (pow_le_pow_left₀ (div_nonneg (le_of_lt hlog_m1_pos) (le_of_lt hlogD0_pos)) h2 5)
          (pow_nonneg (div_nonneg (le_of_lt hlog_m1_pos) (le_of_lt hlogD0_pos)) 5)
          (by norm_num)
    _ ≤ (8 / 10000 : ℝ) * (Real.log y) ^ 5 := by
        have hrew : 225 * (((19 / 18 : ℝ) * Real.log y) / 13.16) ^ 5 =
            (225 * ((19 / 18 : ℝ) / 13.16) ^ 5) * (Real.log y) ^ 5 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (le_of_lt hlog_y_pos) 5)

/-- Dyadic tail upper bound: for ALL `D0 ≤ T` and `U : ℕ`,
`tail1Fin ⌊T⌋₊ U ≤ (4 / 1000) * (log (2 * T))^4 / T`. -/
theorem tail1Fin_upper_all {T : ℝ} (hT : (D0 : ℝ) ≤ T) (U : ℕ) :
    tail1Fin ⌊T⌋₊ U ≤ (4 / 1000 : ℝ) * (Real.log (2 * T)) ^ 4 / T := by
  have hT524 : (524288 : ℝ) ≤ T := by unfold D0 at hT; exact hT
  have hT_pos : 0 < T := by linarith
  have hlog2T_gt : (13.86 : ℝ) < Real.log (2 * T) := by
    have hD0_eq : (2 : ℝ) * (D0 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by unfold D0; norm_num
    have hle : Real.log ((2 : ℝ) ^ (20 : ℕ)) ≤ Real.log (2 * T) := by
      rw [← hD0_eq]; exact Real.log_le_log (by unfold D0; norm_num) (by linarith)
    rw [Real.log_pow] at hle
    have := Real.log_two_gt_d9
    norm_num at *; linarith
  by_cases hU : U ≤ ⌊T⌋₊
  · have hemp : (Finset.Ioc ⌊T⌋₊ U).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    unfold tail1Fin; rw [hemp, Finset.sum_empty]
    positivity
  · -- Single dyadic block bound on `(⌊X⌋₊, ⌊2X⌋₊]`
    have hblk : ∀ X : ℝ, (D0 : ℝ) ≤ X →
        tail1Fin ⌊X⌋₊ ⌊2 * X⌋₊ ≤ (1296 / 1000000 : ℝ) * (Real.log (2 * X)) ^ 4 / X := by
      intro X hX
      have hX524 : (524288 : ℝ) ≤ X := by simpa [D0] using hX
      have hX_pos : 0 < X := by linarith
      have h2X_ge : (D0 : ℝ) ≤ 2 * X := by linarith
      have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
      unfold tail1Fin
      have hsum : ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, F1 p / (p : ℝ) ^ 2 ≤
          ∑ _p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime,
            ((8 / 10000 : ℝ) * (Real.log (2 * X)) ^ 5) / X ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_gt : X < (p : ℝ) := (Nat.floor_lt (le_of_lt hX_pos)).mp hmem.1
        have hFp : F1 p ≤ (8 / 10000 : ℝ) * (Real.log (2 * X)) ^ 5 :=
          le_trans (F1_mono hmem.2) (F1_upper_all h2X_ge)
        exact div_le_div₀ (by positivity) hFp (sq_pos_of_pos hX_pos)
          (pow_le_pow_left₀ (le_of_lt hX_pos) (le_of_lt hp_gt) 2)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have h1 := mul_le_mul_of_nonneg_right (card_primes_dyadic hX) (by positivity :
        (0 : ℝ) ≤ ((8 / 10000 : ℝ) * (Real.log (2 * X)) ^ 5) / X ^ 2)
      have hrew : (162 / 100 : ℝ) * X / Real.log (2 * X) *
            (((8 / 10000 : ℝ) * (Real.log (2 * X)) ^ 5) / X ^ 2) =
          (1296 / 1000000 : ℝ) * (Real.log (2 * X)) ^ 4 / X := by
        field_simp [hX_pos.ne', hlog2X_pos.ne']; ring
      rw [hrew] at h1
      exact le_trans hsum h1
    -- Geometric decay of block terms: `a(2X) ≤ (2/3) * a(X)` for `X ≥ D0`
    let aTerm : ℝ → ℝ := fun X => (1296 / 1000000 : ℝ) * (Real.log (2 * X)) ^ 4 / X
    have hdecay : ∀ X : ℝ, (D0 : ℝ) ≤ X → aTerm (2 * X) ≤ (2 / 3 : ℝ) * aTerm X := by
      intro X hX
      have hX524 : (524288 : ℝ) ≤ X := by simpa [D0] using hX
      have hX_pos : 0 < X := by linarith
      have hlog2X_gt' : (13.86 : ℝ) < Real.log (2 * X) := by
        have hD0_eq : (2 : ℝ) * (D0 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by unfold D0; norm_num
        have hle : Real.log ((2 : ℝ) ^ (20 : ℕ)) ≤ Real.log (2 * X) := by
          rw [← hD0_eq]; exact Real.log_le_log (by unfold D0; norm_num) (by linarith)
        rw [Real.log_pow] at hle
        have := Real.log_two_gt_d9
        norm_num at *; linarith
      have hlog4X : Real.log (2 * (2 * X)) ≤ (20 / 19 : ℝ) * Real.log (2 * X) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have hl2 : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
        linarith
      dsimp only [aTerm]
      have hpow4 : (Real.log (2 * (2 * X))) ^ 4 ≤ ((20 / 19 : ℝ) * Real.log (2 * X)) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog4X 4
      have hnum : (1296 / 1000000 : ℝ) * (Real.log (2 * (2 * X))) ^ 4 / (2 * X) ≤
          (1296 / 1000000 : ℝ) * (((20 / 19 : ℝ) ^ 4 / 2) * (Real.log (2 * X)) ^ 4) / X := by
        have hrew : (1296 / 1000000 : ℝ) * (((20 / 19 : ℝ) ^ 4 / 2) * (Real.log (2 * X)) ^ 4) / X =
            (1296 / 1000000 : ℝ) * ((20 / 19 : ℝ) * Real.log (2 * X)) ^ 4 / (2 * X) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 (by norm_num)) (by positivity)
      have hcoef : (20 / 19 : ℝ) ^ 4 / 2 ≤ 2 / 3 := by norm_num
      have hstep : (1296 / 1000000 : ℝ) * (((20 / 19 : ℝ) ^ 4 / 2) * (Real.log (2 * X)) ^ 4) / X ≤
          (2 / 3 : ℝ) * ((1296 / 1000000 : ℝ) * (Real.log (2 * X)) ^ 4 / X) := by
        have hrew : (2 / 3 : ℝ) * ((1296 / 1000000 : ℝ) * (Real.log (2 * X)) ^ 4 / X) =
            (1296 / 1000000 : ℝ) * ((2 / 3 : ℝ) * (Real.log (2 * X)) ^ 4) / X := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by norm_num))
          (le_of_lt hX_pos)
      exact le_trans hnum hstep
    -- Induction on `K` dyadic blocks: `tail1Fin ⌊T⌋₊ ⌊2^K * T⌋₊ ≤ (∑_{k<K} (2/3)^k) * aTerm T`
    have hK_sum : ∀ K : ℕ,
        tail1Fin ⌊T⌋₊ ⌊(2 : ℝ) ^ K * T⌋₊ ≤
          (∑ k ∈ Finset.range K, (2 / 3 : ℝ) ^ k) * aTerm T := by
      intro K
      induction K with
      | zero =>
        simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_mul]
        unfold tail1Fin; simp
      | succ K ih =>
        have h1 : ⌊T⌋₊ ≤ ⌊(2 : ℝ) ^ K * T⌋₊ :=
          Nat.floor_mono (by have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num); nlinarith)
        have h2 : ⌊(2 : ℝ) ^ K * T⌋₊ ≤ ⌊(2 : ℝ) ^ (K + 1) * T⌋₊ :=
          Nat.floor_mono (by rw [pow_succ']; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ K * T by positivity])
        rw [tail1Fin_split h1 h2, Finset.sum_range_succ, add_mul]
        apply add_le_add ih
        have hX_ge : (D0 : ℝ) ≤ (2 : ℝ) ^ K * T := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num); nlinarith
        have hpow_eq : (2 : ℝ) ^ (K + 1) * T = 2 * ((2 : ℝ) ^ K * T) := by rw [pow_succ']; ring
        rw [hpow_eq]
        have htermK : aTerm ((2 : ℝ) ^ K * T) ≤ (2 / 3 : ℝ) ^ K * aTerm T := by
          clear ih h1 h2 hpow_eq hX_ge
          induction K with
          | zero => simp
          | succ k ihk =>
            have hk_ge : (D0 : ℝ) ≤ (2 : ℝ) ^ k * T := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith
            rw [show (2 : ℝ) ^ (k + 1) * T = 2 * ((2 : ℝ) ^ k * T) by rw [pow_succ']; ring, pow_succ', mul_assoc]
            exact le_trans (hdecay _ hk_ge) (mul_le_mul_of_nonneg_left ihk (by norm_num))
        exact le_trans (hblk _ hX_ge) htermK
    -- Choose `K := U` so `U ≤ ⌊2^U * T⌋₊`
    have hU_le : U ≤ ⌊(2 : ℝ) ^ U * T⌋₊ := by
      apply Nat.le_floor
      have h1 : (U : ℝ) ≤ (2 : ℝ) ^ U := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
      nlinarith
    have htail_mono : tail1Fin ⌊T⌋₊ U ≤ tail1Fin ⌊T⌋₊ ⌊(2 : ℝ) ^ U * T⌋₊ := by
      rw [tail1Fin_split (by omega) hU_le]
      have hnn : 0 ≤ tail1Fin U ⌊(2 : ℝ) ^ U * T⌋₊ :=
        Finset.sum_nonneg (fun p _ => div_nonneg (le_trans (by norm_num) (F1_ge_one p)) (sq_nonneg _))
      linarith
    have hgeom : ∑ k ∈ Finset.range U, (2 / 3 : ℝ) ^ k ≤ 3 := by
      have h := geom_sum_le_inv (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num) U
      norm_num at h; exact h
    have ha_nn : 0 ≤ aTerm T := by dsimp only [aTerm]; positivity
    calc tail1Fin ⌊T⌋₊ U
        ≤ (∑ k ∈ Finset.range U, (2 / 3 : ℝ) ^ k) * aTerm T := le_trans htail_mono (hK_sum U)
      _ ≤ 3 * aTerm T := mul_le_mul_of_nonneg_right hgeom ha_nn
      _ ≤ (4 / 1000 : ℝ) * (Real.log (2 * T)) ^ 4 / T := by
          dsimp only [aTerm]
          have hrew : 3 * ((1296 / 1000000 : ℝ) * (Real.log (2 * T)) ^ 4 / T) =
              (3888 / 1000000 : ℝ) * (Real.log (2 * T)) ^ 4 / T := by ring
          rw [hrew]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (le_of_lt hT_pos)

/-- Concrete tail bound above `D0 = 524,288`: `tail1Fin D0 U ≤ 3 / 10000` for ALL `U : ℕ`. -/
lemma tail1Fin_D0_upper (U : ℕ) : tail1Fin D0 U ≤ 3 / 10000 := by
  have h := tail1Fin_upper_all (T := (D0 : ℝ)) le_rfl U
  rw [Nat.floor_natCast] at h
  have hlog : Real.log (2 * (D0 : ℝ)) < 13.87 := by
    have hD0_eq : 2 * (D0 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by unfold D0; norm_num
    rw [hD0_eq, Real.log_pow]
    have := Real.log_two_lt_d9
    norm_num at *; linarith
  have hlog_nn : 0 ≤ Real.log (2 * (D0 : ℝ)) := Real.log_nonneg (by unfold D0; norm_num)
  have hpow : (Real.log (2 * (D0 : ℝ))) ^ 4 ≤ (13.87 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hlog_nn (le_of_lt hlog) 4
  have hnum : (4 / 1000 : ℝ) * (13.87 : ℝ) ^ 4 / (D0 : ℝ) ≤ 3 / 10000 := by
    unfold D0; norm_num
  have hstep : (4 / 1000 : ℝ) * (Real.log (2 * (D0 : ℝ))) ^ 4 / (D0 : ℝ) ≤
      (4 / 1000 : ℝ) * (13.87 : ℝ) ^ 4 / (D0 : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by unfold D0; norm_num)
  exact le_trans h (le_trans hstep hnum)

/-- Telescoping bound: `∑_{n=3}^{N} n^{-3/2} ≤ 3` (zero integrals!). -/
private lemma sum_inv_rpow_32_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 3 N, (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_n1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hdiff_sq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
      have : (Real.sqrt (n : ℝ)) ^ 2 - (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
        rw [Real.sq_sqrt (le_of_lt hn_pos), Real.sq_sqrt (le_of_lt hn1_pos), hcast]; ring
      linarith
    have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hrpow, div_sub_div _ _ hsq_n1.ne' hsq_n.ne']
    rw [div_le_div_iff₀ (mul_pos hn_pos hsq_n) (mul_pos hsq_n1 hsq_n)]
    have hsq_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
    have hmul : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (n : ℝ)) ≥ 1 := by
      have h1 : 0 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) := by linarith
      nlinarith
    have hprod : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hsq_le (le_of_lt hsq_n)
        _ = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
    have hRHS : (2 * Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) =
        ((Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (n : ℝ))) * (n : ℝ) := by ring
    nlinarith
  have htele : ∀ m : ℕ, 2 ≤ m →
      ∑ n ∈ Finset.Icc 3 m, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) =
        2 / Real.sqrt 2 - 2 / Real.sqrt (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : m = 1
      · subst hm2; simp
      · have hm_ge2 : 2 ≤ m := by omega
        have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hm_ge2]
        simp only [Nat.add_sub_cancel]
        ring
  by_cases hN2 : N < 3
  · have hemp : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; norm_num
  · calc ∑ n ∈ Finset.Icc 3 N, (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
        ≤ ∑ n ∈ Finset.Icc 3 N, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum (fun n hn => hstep n (by have := (Finset.mem_Icc.mp hn).1; omega))
      _ = 2 / Real.sqrt 2 - 2 / Real.sqrt (N : ℝ) := htele N (by omega)
      _ ≤ 2 / Real.sqrt 2 := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (N : ℝ) by positivity]
      _ ≤ 3 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith

lemma S34_le_three_mul_F34 (T : ℕ) : S34 T ≤ 3 * F34 T := by
  unfold S34
  calc ∑ p ∈ oddPrimesLe T, (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2)
      ≤ ∑ p ∈ oddPrimesLe T, F34 T * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hle : p ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hFp : F34 p - 1 ≤ F34 T := by linarith [F34_mono hle]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hFp (by positivity)
    _ = F34 T * ∑ p ∈ oddPrimesLe T, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ F34 T * ∑ n ∈ Finset.Icc 3 T, (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (F34_ge_one T))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ F34 T * 3 := mul_le_mul_of_nonneg_left (sum_inv_rpow_32_le T) (le_trans (by norm_num) (F34_ge_one T))
    _ = 3 * F34 T := mul_comm _ _

/-- Dyadic upper bound on `F34 ⌊T⌋₊` for ALL `T ≥ D0 = 524,288`:
`F34 ⌊T⌋₊ ≤ exp (23 + (26 / 10) * T^{1/4})`. -/
theorem F34_upper_all {T : ℝ} (hT : (D0 : ℝ) ≤ T) :
    F34 ⌊T⌋₊ ≤ Real.exp (23 + (26 / 10 : ℝ) * T ^ ((1 : ℝ) / 4)) := by
  have hD0_pos : (0 : ℝ) < (D0 : ℝ) := by unfold D0; norm_num
  have hT_pos : 0 < T := lt_of_lt_of_le hD0_pos hT
  -- Single dyadic step: `F34 ⌊2X⌋₊ ≤ F34 ⌊X⌋₊ * exp (0.41 * X^{1/4})` for `X ≥ D0`
  have hstep : ∀ X : ℝ, (D0 : ℝ) ≤ X →
      F34 ⌊2 * X⌋₊ ≤ F34 ⌊X⌋₊ * Real.exp ((41 / 100 : ℝ) * X ^ ((1 : ℝ) / 4)) := by
    intro X hX
    have hX524 : (524288 : ℝ) ≤ X := by unfold D0 at hX; exact hX
    have hX_pos : 0 < X := by linarith
    have hfl_ge2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hfl_le : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
    rw [F34_split hfl_ge2 hfl_le]
    apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (F34_ge_one _))
    have h2X_u : ((2 : ℝ) / X) ^ ((3 : ℝ) / 4) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) / X ≤ 1 / 16 := by rw [div_le_div_iff₀ hX_pos (by norm_num)]; linarith
      have h2 : ((2 : ℝ) / X) ^ ((3 : ℝ) / 4) ≤ (1 / 16 : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : (1 / 16 : ℝ) ^ ((3 : ℝ) / 4) = 1 / 8 := by
        rw [show (1 / 16 : ℝ) = ((1 / 2 : ℝ) ^ (4 : ℕ)) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hprod : ∏ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime,
          (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ ≤
        Real.exp ((((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card : ℝ) *
          (2 * ((2 : ℝ) / X) ^ ((3 : ℝ) / 4))) := by
      calc _ ≤ ∏ _p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime,
              Real.exp (2 * ((2 : ℝ) / X) ^ ((3 : ℝ) / 4)) := by
            apply real_prod_le_prod
            · intro p hp
              have hpa := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              have := F34_factor_ge_one (p := p) (by omega); linarith
            · intro p hp
              have hpa := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              have hp_gt : X < (p : ℝ) := (Nat.floor_lt hX_pos.le).mp hpa
              have hu_le : ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4) ≤ ((2 : ℝ) / X) ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow (by positivity)
                  (div_le_div_of_nonneg_left (by norm_num) hX_pos (le_of_lt hp_gt)) (by norm_num)
              have hinv_le : (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ ≤
                  (1 - ((2 : ℝ) / X) ^ ((3 : ℝ) / 4))⁻¹ :=
                inv_anti₀ (by linarith) (by linarith)
              set u := ((2 : ℝ) / X) ^ ((3 : ℝ) / 4)
              have hu0 : 0 ≤ u := Real.rpow_nonneg (by positivity) _
              have hinv_2u : (1 - u)⁻¹ ≤ 2 * u + 1 := by
                rw [inv_le_iff_one_le_mul₀ (by linarith)]
                nlinarith
              exact le_trans hinv_le (le_trans hinv_2u (Real.add_one_le_exp _))
        _ = (Real.exp (2 * ((2 : ℝ) / X) ^ ((3 : ℝ) / 4))) ^
              ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card := by rw [Finset.prod_const]
        _ = Real.exp _ := by rw [← Real.exp_nat_mul]
    apply le_trans hprod (Real.exp_le_exp.mpr _)
    have hlog2X_gt : (13.86 : ℝ) < Real.log (2 * X) := by
      have hD0_eq : 2 * (D0 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by unfold D0; norm_num
      have hle : Real.log ((2 : ℝ) ^ (20 : ℕ)) ≤ Real.log (2 * X) := by
        rw [← hD0_eq]; exact Real.log_le_log (by unfold D0; norm_num) (by linarith)
      rw [Real.log_pow] at hle
      have := Real.log_two_gt_d9
      norm_num at *; linarith
    have hcnt : (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card : ℝ) ≤ (12 / 100 : ℝ) * X := by
      have h1 := card_primes_dyadic hX
      have h2 : (162 / 100 : ℝ) * X / Real.log (2 * X) ≤ (162 / 100 : ℝ) * X / 13.86 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hlog2X_gt)
      have h3 : (162 / 100 : ℝ) * X / 13.86 = (162 / 1386 : ℝ) * X := by ring
      linarith
    have h2_34 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 17 / 10 := by
      have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (17 / 10 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hgt
      have hlt : (17 / 10 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 4) := by linarith
      have := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 4 ≠ 0)
      linarith
    have hX_pow : X * ((2 : ℝ) / X) ^ ((3 : ℝ) / 4) = (2 : ℝ) ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by
      rw [Real.div_rpow (by norm_num) (le_of_lt hX_pos)]
      have hx1 : X = X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hx34 : X ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      calc X * ((2 : ℝ) ^ ((3 : ℝ) / 4) / X ^ ((3 : ℝ) / 4))
          = (X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4)) * ((2 : ℝ) ^ ((3 : ℝ) / 4) / X ^ ((3 : ℝ) / 4)) := by
            conv_lhs => arg 1; rw [hx1]
        _ = (2 : ℝ) ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by field_simp [hx34]
    calc (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).card : ℝ) * (2 * ((2 : ℝ) / X) ^ ((3 : ℝ) / 4))
        ≤ ((12 / 100 : ℝ) * X) * (2 * ((2 : ℝ) / X) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = (24 / 100 : ℝ) * (X * ((2 : ℝ) / X) ^ ((3 : ℝ) / 4)) := by ring
      _ = (24 / 100 : ℝ) * ((2 : ℝ) ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4)) := by rw [hX_pow]
      _ ≤ (24 / 100 : ℝ) * ((17 / 10 : ℝ) * X ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_34 (by positivity)) (by norm_num)
      _ ≤ (41 / 100 : ℝ) * X ^ ((1 : ℝ) / 4) := by
          have : (0 : ℝ) ≤ X ^ ((1 : ℝ) / 4) := by positivity
          linarith
  -- Induction on dyadic powers `2^m * D0`
  have hdyad : ∀ m : ℕ,
      F34 (2 ^ m * D0) ≤
        F34 D0 * Real.exp ((41 / 100 : ℝ) *
          ∑ k ∈ Finset.range m, ((2 : ℝ) ^ k * (D0 : ℝ)) ^ ((1 : ℝ) / 4)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hX_ge : (D0 : ℝ) ≤ (2 : ℝ) ^ m * (D0 : ℝ) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
      have hs := hstep _ hX_ge
      have hfl1 : ⌊(2 : ℝ) ^ m * (D0 : ℝ)⌋₊ = 2 ^ m * D0 := by
        have : (2 : ℝ) ^ m * (D0 : ℝ) = ((2 ^ m * D0 : ℕ) : ℝ) := by push_cast; rfl
        rw [this, Nat.floor_natCast]
      have hfl2 : ⌊2 * ((2 : ℝ) ^ m * (D0 : ℝ))⌋₊ = 2 ^ (m + 1) * D0 := by
        have : 2 * ((2 : ℝ) ^ m * (D0 : ℝ)) = ((2 ^ (m + 1) * D0 : ℕ) : ℝ) := by
          push_cast; rw [pow_succ']; ring
        rw [this, Nat.floor_natCast]
      rw [hfl1, hfl2] at hs
      calc F34 (2 ^ (m + 1) * D0)
          ≤ F34 (2 ^ m * D0) * Real.exp ((41 / 100 : ℝ) * ((2 : ℝ) ^ m * (D0 : ℝ)) ^ ((1 : ℝ) / 4)) := hs
        _ ≤ (F34 D0 * Real.exp ((41 / 100 : ℝ) * ∑ k ∈ Finset.range m, ((2 : ℝ) ^ k * (D0 : ℝ)) ^ ((1 : ℝ) / 4))) *
              Real.exp ((41 / 100 : ℝ) * ((2 : ℝ) ^ m * (D0 : ℝ)) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)
        _ = F34 D0 * Real.exp ((41 / 100 : ℝ) *
              ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) ^ k * (D0 : ℝ)) ^ ((1 : ℝ) / 4)) := by
            rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add]
  -- Pick `m := Nat.log 2 (⌊T⌋₊ / D0)` so `2^m * D0 ≤ T < 2^(m+1) * D0`
  have hq_pos : 1 ≤ ⌊T⌋₊ / D0 :=
    (Nat.le_div_iff_mul_le (by unfold D0; decide)).mpr (by simpa using Nat.le_floor hT)
  set m := Nat.log 2 (⌊T⌋₊ / D0)
  have hm_lo : (2 : ℝ) ^ m * (D0 : ℝ) ≤ T := by
    have h1 : 2 ^ m * D0 ≤ ⌊T⌋₊ :=
      le_trans (Nat.mul_le_mul_right D0 (Nat.pow_log_le_self 2 (by omega))) (Nat.div_mul_le_self _ _)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (le_of_lt hT_pos))
  have hm_hi : ⌊T⌋₊ < 2 ^ (m + 1) * D0 := by
    have h1 : ⌊T⌋₊ / D0 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (⌊T⌋₊ / D0)
    have h2 := Nat.lt_div_mul_add (a := ⌊T⌋₊) (by unfold D0; decide : 0 < D0)
    have h3 : (⌊T⌋₊ / D0 + 1) * D0 ≤ 2 ^ (m + 1) * D0 := Nat.mul_le_mul_right D0 h1
    nlinarith
  -- Bound the geometric sum `∑_{k=0}^{m} (2^k * D0)^{1/4} ≤ 6.3 * T^{1/4}`
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_le : r ≤ 1000 / 1189 := by
    have h4 : (1189 / 1000 : ℝ) ^ (4 : ℕ) ≤ 2 := by norm_num
    have h1 : (1189 / 1000 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := by
      by_contra hgt
      have hlt : (2 : ℝ) ^ ((1 : ℝ) / 4) < 1189 / 1000 := by linarith
      have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this
    have hr_eq : r = ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      dsimp only [r]; rw [neg_div, Real.rpow_neg (by norm_num)]
    rw [hr_eq, show (1000 / 1189 : ℝ) = (1189 / 1000 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h1
  have hsum_le : ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) ^ k * (D0 : ℝ)) ^ ((1 : ℝ) / 4) ≤
      (63 / 10 : ℝ) * T ^ ((1 : ℝ) / 4) := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((2 : ℝ) ^ k * (D0 : ℝ)) ^ ((1 : ℝ) / 4) =
          ((2 : ℝ) ^ m * (D0 : ℝ)) ^ ((1 : ℝ) / 4) * r ^ (m - k) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Real.mul_rpow (by positivity) (le_of_lt hD0_pos),
        Real.mul_rpow (by positivity) (le_of_lt hD0_pos)]
      have hpow_eq : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 4) = ((2 : ℝ) ^ m) ^ ((1 : ℝ) / 4) * r ^ (m - k) := by
        dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) m,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 4)) (m - k), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [Nat.cast_sub hkm]; ring
      rw [hpow_eq]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrev : ∑ k ∈ Finset.range (m + 1), r ^ (m - k) = ∑ j ∈ Finset.range (m + 1), r ^ j := by
      apply Finset.sum_bij (fun k _ => m - k)
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev]
    have hgeom : ∑ j ∈ Finset.range (m + 1), r ^ j ≤ 63 / 10 := by
      have h1 := geom_sum_le_inv (le_of_lt hr_pos) (lt_of_le_of_lt hr_le (by norm_num)) (m + 1)
      have h2 : (1 - r)⁻¹ ≤ (1 - 1000 / 1189 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      have h3 : (1 - 1000 / 1189 : ℝ)⁻¹ ≤ 63 / 10 := by norm_num
      exact le_trans h1 (le_trans h2 h3)
    have hbase : ((2 : ℝ) ^ m * (D0 : ℝ)) ^ ((1 : ℝ) / 4) ≤ T ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hm_lo (by norm_num)
    calc ((2 : ℝ) ^ m * (D0 : ℝ)) ^ ((1 : ℝ) / 4) * ∑ j ∈ Finset.range (m + 1), r ^ j
        ≤ T ^ ((1 : ℝ) / 4) * (63 / 10 : ℝ) :=
          mul_le_mul hbase hgeom (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = (63 / 10 : ℝ) * T ^ ((1 : ℝ) / 4) := mul_comm _ _
  have hF34_D0 : F34 D0 ≤ Real.exp 23 := by
    have h1 : F34 D0 ≤ 6000000000 := analytic_finite_bounds.2.2.2.1
    have h2 : (6000000000 : ℝ) ≤ (2.71 : ℝ) ^ (23 : ℕ) := by norm_num
    have h3 : (2.71 : ℝ) ^ (23 : ℕ) ≤ Real.exp 23 := by
      have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hp := pow_le_pow_left₀ (by norm_num) (le_of_lt he) 23
      rwa [← Real.exp_nat_mul, mul_one] at hp
    linarith
  calc F34 ⌊T⌋₊
      ≤ F34 (2 ^ (m + 1) * D0) := F34_mono (le_of_lt hm_hi)
    _ ≤ F34 D0 * Real.exp ((41 / 100 : ℝ) *
          ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) ^ k * (D0 : ℝ)) ^ ((1 : ℝ) / 4)) := hdyad (m + 1)
    _ ≤ Real.exp 23 * Real.exp ((26 / 10 : ℝ) * T ^ ((1 : ℝ) / 4)) := by
        apply mul_le_mul hF34_D0 (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) (Real.exp_nonneg _)
        have h1 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 41 / 100)
        have hT4_nn : (0 : ℝ) ≤ T ^ ((1 : ℝ) / 4) := by positivity
        linarith
    _ = Real.exp (23 + (26 / 10 : ℝ) * T ^ ((1 : ℝ) / 4)) := (Real.exp_add _ _).symm

/-! ## Section 3: Four-regime heavy count `|s| ≤ 0.600 * R / log R` for all `R ≥ 2^{48}` -/

private lemma L_mul_exp_neg_quarter_le {L₀ L : ℝ} (h4 : 4 ≤ L₀) (hL : L₀ ≤ L) :
    L * Real.exp (-L / 4) ≤ L₀ * Real.exp (-L₀ / 4) := by
  have hd : 0 ≤ L - L₀ := by linarith
  have hexp : L / L₀ ≤ Real.exp ((L - L₀) / 4) := by
    have h1 : (L - L₀) / 4 + 1 ≤ Real.exp ((L - L₀) / 4) := Real.add_one_le_exp _
    have h2 : L / L₀ = (L - L₀) / L₀ + 1 := by field_simp [show L₀ ≠ 0 by linarith]; ring
    have h3 : (L - L₀) / L₀ ≤ (L - L₀) / 4 := div_le_div_of_nonneg_left hd (by norm_num) h4
    linarith
  have hmul : L ≤ L₀ * Real.exp ((L - L₀) / 4) := by
    have h := (div_le_iff₀ (by linarith : (0 : ℝ) < L₀)).mp hexp
    linarith
  have hrew : Real.exp ((L - L₀) / 4) * Real.exp (-L / 4) = Real.exp (-L₀ / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc L * Real.exp (-L / 4)
      ≤ (L₀ * Real.exp ((L - L₀) / 4)) * Real.exp (-L / 4) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
    _ = L₀ * Real.exp (-L₀ / 4) := by rw [mul_assoc, hrew]

private lemma exp_ge_cube_div_six {y : ℝ} (hy : 0 ≤ y) : y ^ 3 / 6 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  linarith

private lemma log_div_rpow_1_8 {y : ℝ} (hy : 1 ≤ y) :
    Real.log y / y ^ ((1 : ℝ) / 8) ≤ 3 := by
  have hy_pos : 0 < y := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hr_pos : 0 < y ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hy_pos _
  have h1 := Real.log_le_sub_one_of_pos (div_pos hr_pos he_pos)
  rw [Real.log_div hr_pos.ne' he_pos.ne', Real.log_rpow hy_pos, Real.log_exp] at h1
  have h2 : Real.log y / y ^ ((1 : ℝ) / 8) ≤ 8 / Real.exp 1 := by
    rw [div_le_div_iff₀ hr_pos he_pos]
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 8 * Real.log y ≤ y ^ ((1 : ℝ) / 8) / Real.exp 1 by linarith)
      (le_of_lt he_pos)
    rw [div_mul_cancel₀ _ he_pos.ne'] at hmul
    linarith
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : 8 / Real.exp 1 ≤ 3 := by
    rw [div_le_iff₀ he_pos]; linarith
  exact le_trans h2 h3

/-- Master heavy-count bound across ALL `R ≥ 2^{48}`: `|s| ≤ (600 / 1000) * R / log R`. -/
theorem card_heavy_le_analytic {R : ℚ} (hR : (2 : ℚ) ^ 48 ≤ R)
    (s : Finset (List ℕ)) (hs : ∀ Q ∈ s, IsHeavyQ R Q) :
    (s.card : ℝ) ≤ (600 / 1000 : ℝ) * (R : ℝ) / Real.log (R : ℝ) := by
  have hR_r : (2 : ℝ) ^ (48 : ℕ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_ge4 : (4 : ℚ) ≤ R := le_trans (by norm_num) hR
  set L := Real.log (R : ℝ)
  have hL_ge : (33.27 : ℝ) ≤ L := by
    have h1 : Real.log ((2 : ℝ) ^ (48 : ℕ)) ≤ L := Real.log_le_log (by positivity) hR_r
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    norm_num at *; linarith
  have hL_pos : 0 < L := by linarith
  have hR_neg14 : (R : ℝ) ^ ((3 : ℝ) / 4) = (R : ℝ) * Real.exp (-L / 4) := by
    have h1 : (R : ℝ) ^ ((3 : ℝ) / 4) = (R : ℝ) ^ (1 + (-1 / 4 : ℝ)) := by norm_num
    rw [h1, Real.rpow_add hR_pos, Real.rpow_one, Real.rpow_def_of_pos hR_pos]
    congr 2; ring
  -- Helper: reducing `card_heavy_le_rankin_split` at cutoff `T` to `L * exp(-L/4) * S34 T + L * tail ≤ 0.600`
  have hreduce : ∀ (T : ℕ) (hT : 3 ≤ T) (sbd tbd : ℝ),
      S34 T ≤ sbd →
      tail1Fin T (max T ⌊Real.sqrt (R : ℝ)⌋₊) ≤ tbd →
      L * Real.exp (-L / 4) * sbd + L * tbd ≤ 600 / 1000 →
      (s.card : ℝ) ≤ (600 / 1000 : ℝ) * (R : ℝ) / L := by
    intro T hT sbd tbd hsbd htbd htot
    have hsp := card_heavy_le_rankin_split hR_ge4 s hs T hT
    rw [hR_neg14] at hsp
    have h1 : (R : ℝ) * Real.exp (-L / 4) * S34 T +
        (R : ℝ) * tail1Fin T (max T ⌊Real.sqrt (R : ℝ)⌋₊) ≤
        (R : ℝ) * (Real.exp (-L / 4) * sbd + tbd) := by
      have ha := mul_le_mul_of_nonneg_left hsbd (mul_nonneg (le_of_lt hR_pos) (Real.exp_nonneg (-L / 4)))
      have hb := mul_le_mul_of_nonneg_left htbd (le_of_lt hR_pos)
      linarith
    have h2 : Real.exp (-L / 4) * sbd + tbd ≤ (600 / 1000 : ℝ) / L := by
      rw [le_div_iff₀ hL_pos]; linarith
    have h3 : (R : ℝ) * (Real.exp (-L / 4) * sbd + tbd) ≤ (600 / 1000 : ℝ) * (R : ℝ) / L := by
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt hR_pos)
      linarith [show (R : ℝ) * ((600 / 1000 : ℝ) / L) = (600 / 1000 : ℝ) * (R : ℝ) / L by ring]
    exact le_trans hsp (le_trans h1 h3)
  have hfin := analytic_finite_bounds
  have he1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  -- Helper: `tail1Fin T U ≤ tail1Fin T D0 + 3 / 10000` for `T ≤ D0`
  have htail_via_D0 : ∀ (T U : ℕ), T ≤ D0 → tail1Fin T U ≤ tail1Fin T D0 + 3 / 10000 := by
    intro T U hTD0
    by_cases hU : U ≤ D0
    · have hsub : (Finset.Ioc T U).filter Nat.Prime ⊆ (Finset.Ioc T D0).filter Nat.Prime := by
        intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
        exact ⟨⟨hp.1.1, le_trans hp.1.2 hU⟩, hp.2⟩
      have h1 : tail1Fin T U ≤ tail1Fin T D0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
          div_nonneg (le_trans (by norm_num) (F1_ge_one p)) (sq_nonneg _))
      linarith
    · rw [tail1Fin_split hTD0 (by omega)]
      linarith [tail1Fin_D0_upper U]
  -- Dispatch across the 4 regimes
  by_cases hR1 : L ≤ 40
  · -- Regime A1: `33.27 ≤ L ≤ 40`, `T = 2000`
    apply hreduce 2000 (by decide) 37 (63 / 10000) hfin.1
      (by have := htail_via_D0 2000 (max 2000 ⌊Real.sqrt (R : ℝ)⌋₊) (by unfold D0; decide); linarith [hfin.2.2.2.2.1])
    have hLexp := L_mul_exp_neg_quarter_le (L := L) (by norm_num : (4 : ℝ) ≤ 33.27) hL_ge
    have hexp_lo : (3900 : ℝ) ≤ Real.exp (33.27 / 4) := by
      have hsplit : (33.27 / 4 : ℝ) = ((8 : ℕ) : ℝ) * 1 + 0.3175 := by norm_num
      rw [hsplit, Real.exp_add, Real.exp_nat_mul]
      have h8 : (2.71828 : ℝ) ^ (8 : ℕ) ≤ (Real.exp 1) ^ (8 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt he1) 8
      have hrem : (1.3175 : ℝ) ≤ Real.exp 0.3175 := by
        linarith [Real.add_one_le_exp (0.3175 : ℝ)]
      have hnum : (3900 : ℝ) ≤ (2.71828 : ℝ) ^ (8 : ℕ) * 1.3175 := by norm_num
      nlinarith
    have hinv : Real.exp (-33.27 / 4) ≤ 1 / 3900 := by
      rw [neg_div, Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp_lo
    nlinarith
  · by_cases hR2 : L ≤ 60
    · -- Regime A2: `40 < L ≤ 60`, `T = 2000`
      apply hreduce 2000 (by decide) 37 (63 / 10000) hfin.1
        (by have := htail_via_D0 2000 (max 2000 ⌊Real.sqrt (R : ℝ)⌋₊) (by unfold D0; decide); linarith [hfin.2.2.2.2.1])
      have hLexp := L_mul_exp_neg_quarter_le (L := L) (by norm_num : (4 : ℝ) ≤ 40) (by linarith)
      have hexp_lo : (22000 : ℝ) ≤ Real.exp (40 / 4) := by
        have hsplit : (40 / 4 : ℝ) = ((10 : ℕ) : ℝ) * 1 := by norm_num
        rw [hsplit, Real.exp_nat_mul]
        have h10 : (2.71828 : ℝ) ^ (10 : ℕ) ≤ (Real.exp 1) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (le_of_lt he1) 10
        have hnum : (22000 : ℝ) ≤ (2.71828 : ℝ) ^ (10 : ℕ) := by norm_num
        linarith
      have hinv : Real.exp (-40 / 4) ≤ 1 / 22000 := by
        rw [neg_div, Real.exp_neg, inv_eq_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp_lo
      nlinarith
    · by_cases hR3 : L ≤ 220
      · -- Regime B: `60 < L ≤ 220`, `T = 10000`
        apply hreduce 10000 (by decide) 151 (18 / 10000) hfin.2.1
          (by have := htail_via_D0 10000 (max 10000 ⌊Real.sqrt (R : ℝ)⌋₊) (by unfold D0; decide); linarith [hfin.2.2.2.2.2])
        have hLexp := L_mul_exp_neg_quarter_le (L := L) (by norm_num : (4 : ℝ) ≤ 60) (by linarith)
        have hexp_lo : (3000000 : ℝ) ≤ Real.exp (60 / 4) := by
          have hsplit : (60 / 4 : ℝ) = ((15 : ℕ) : ℝ) * 1 := by norm_num
          rw [hsplit, Real.exp_nat_mul]
          have h15 : (2.71 : ℝ) ^ (15 : ℕ) ≤ (Real.exp 1) ^ (15 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 15
          have hnum : (3000000 : ℝ) ≤ (2.71 : ℝ) ^ (15 : ℕ) := by norm_num
          linarith
        have hinv : Real.exp (-60 / 4) ≤ 1 / 3000000 := by
          rw [neg_div, Real.exp_neg, inv_eq_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp_lo
        nlinarith
      · by_cases hR4 : L ≤ 1500
        · -- Regime C: `220 < L ≤ 1500`, `T = D0 = 524,288`
          have hS34_D0 : S34 D0 ≤ 18000000000 := by
            have := S34_le_three_mul_F34 D0; linarith [hfin.2.2.2.1]
          apply hreduce D0 (by unfold D0; decide) 18000000000 (3 / 10000) hS34_D0
            (tail1Fin_D0_upper _)
          have hLexp := L_mul_exp_neg_quarter_le (L := L) (by norm_num : (4 : ℝ) ≤ 220) (by linarith)
          have hexp_lo : (10 ^ (20 : ℕ) : ℝ) ≤ Real.exp (220 / 4) := by
            have hsplit : (220 / 4 : ℝ) = ((55 : ℕ) : ℝ) * 1 := by norm_num
            rw [hsplit, Real.exp_nat_mul]
            have h55 : (2.7 : ℝ) ^ (55 : ℕ) ≤ (Real.exp 1) ^ (55 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) (by linarith) 55
            have hnum : (10 ^ (20 : ℕ) : ℝ) ≤ (2.7 : ℝ) ^ (55 : ℕ) := by norm_num
            linarith
          have hinv : Real.exp (-220 / 4) ≤ 1 / 10 ^ (20 : ℕ) := by
            rw [neg_div, Real.exp_neg, inv_eq_one_div]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp_lo
          nlinarith
        · -- Regime D: `L > 1500`, `T = ⌊L^2⌋₊ ≥ 2,250,000 > D0`
          have hL1500 : (1500 : ℝ) < L := by linarith
          have hL2_ge : (D0 : ℝ) ≤ L ^ 2 := by norm_num [D0]; nlinarith
          set T := ⌊L ^ 2⌋₊
          have hT_ge3 : 3 ≤ T := Nat.le_floor (by norm_num; nlinarith)
          have hS34_T : S34 T ≤ 3 * Real.exp (23 + (26 / 10 : ℝ) * Real.sqrt L) := by
            have h1 := S34_le_three_mul_F34 T
            have h2 := F34_upper_all hL2_ge
            have hpow : (L ^ 2) ^ ((1 : ℝ) / 4) = Real.sqrt L := by
              rw [← Real.rpow_natCast L 2, ← Real.rpow_mul (le_of_lt hL_pos), Real.sqrt_eq_rpow]
              norm_num
            rw [hpow] at h2
            linarith
          have htail_T : tail1Fin T (max T ⌊Real.sqrt (R : ℝ)⌋₊) ≤
              (4 / 1000 : ℝ) * (Real.log (2 * L ^ 2)) ^ 4 / L ^ 2 :=
            tail1Fin_upper_all hL2_ge _
          apply hreduce T hT_ge3
            (3 * Real.exp (23 + (26 / 10 : ℝ) * Real.sqrt L))
            ((4 / 1000 : ℝ) * (Real.log (2 * L ^ 2)) ^ 4 / L ^ 2)
            hS34_T htail_T
          -- Small part ≤ 0.01: `23 + 2.6 √L ≤ L / 8` for `L ≥ 1500`, so `3 * L * exp(-L/8) ≤ 9216/L^2 < 0.01`
          have hsmall : L * Real.exp (-L / 4) * (3 * Real.exp (23 + (26 / 10 : ℝ) * Real.sqrt L)) ≤
              1 / 100 := by
            have hsq_ge : (38 : ℝ) ≤ Real.sqrt L := by
              rw [show (38 : ℝ) = Real.sqrt (38 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt (by nlinarith)
            have hsq_sq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (le_of_lt hL_pos)
            have hexp_arg : 23 + (26 / 10 : ℝ) * Real.sqrt L - L / 4 ≤ -(L / 8) := by
              nlinarith
            have hcomb : Real.exp (-L / 4) * Real.exp (23 + (26 / 10 : ℝ) * Real.sqrt L) ≤
                Real.exp (-(L / 8)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            have hcube := exp_ge_cube_div_six (y := L / 8) (by positivity)
            have hinv : Real.exp (-(L / 8)) ≤ 3072 / L ^ 3 := by
              rw [Real.exp_neg, inv_eq_one_div]
              have hcube' : L ^ 3 / 3072 ≤ Real.exp (L / 8) := by linarith [show (L / 8) ^ 3 / 6 = L ^ 3 / 3072 by ring]
              have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) < L ^ 3 / 3072) hcube'
              rwa [one_div_div] at h1
            have hstep : L * Real.exp (-L / 4) * (3 * Real.exp (23 + (26 / 10 : ℝ) * Real.sqrt L)) ≤
                3 * L * (3072 / L ^ 3) := by
              have : L * Real.exp (-L / 4) * (3 * Real.exp (23 + (26 / 10 : ℝ) * Real.sqrt L)) =
                  3 * L * (Real.exp (-L / 4) * Real.exp (23 + (26 / 10 : ℝ) * Real.sqrt L)) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left (le_trans hcomb hinv) (by positivity)
            have hfinal : 3 * L * (3072 / L ^ 3) ≤ 1 / 100 := by
              have hrew : 3 * L * (3072 / L ^ 3) = 9216 / L ^ 2 := by
                field_simp [hL_pos.ne']; ring
              rw [hrew, div_le_iff₀ (sq_pos_of_pos hL_pos)]
              nlinarith
            exact le_trans hstep hfinal
          -- Large part ≤ 0.50: `L * 0.004 * (log(2 L^2))^4 / L^2 = 0.004 * (log(2 L^2))^4 / L ≤ 0.50`
          have hlarge : L * ((4 / 1000 : ℝ) * (Real.log (2 * L ^ 2)) ^ 4 / L ^ 2) ≤ 50 / 100 := by
            have h2L2_ge1 : (1 : ℝ) ≤ 2 * L ^ 2 := by nlinarith
            have hlr := log_div_rpow_1_8 h2L2_ge1
            have hlr4 : (Real.log (2 * L ^ 2)) ^ 4 / (2 * L ^ 2) ^ ((1 : ℝ) / 2) ≤ 81 := by
              have h := pow_le_pow_left₀ (div_nonneg (Real.log_nonneg h2L2_ge1) (by positivity)) hlr 4
              rw [div_pow, ← Real.rpow_natCast ((2 * L ^ 2) ^ ((1 : ℝ) / 8)) 4,
                ← Real.rpow_mul (by positivity)] at h
              norm_num at h; exact h
            have hsq_eq : (2 * L ^ 2) ^ ((1 : ℝ) / 2) = Real.sqrt 2 * L := by
              rw [Real.mul_rpow (by norm_num) (sq_nonneg L), ← Real.sqrt_eq_rpow,
                ← Real.rpow_natCast L 2, ← Real.rpow_mul (le_of_lt hL_pos)]
              norm_num
            rw [hsq_eq] at hlr4
            have hsq2_le : Real.sqrt 2 ≤ 15 / 10 := by
              rw [show (15 / 10 : ℝ) = Real.sqrt ((15 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt (by norm_num)
            have h4L : (Real.log (2 * L ^ 2)) ^ 4 / L ≤ 81 * (15 / 10) := by
              have h1 : (Real.log (2 * L ^ 2)) ^ 4 ≤ 81 * (Real.sqrt 2 * L) :=
                (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hL_pos)).mp hlr4
              rw [div_le_iff₀ hL_pos]
              nlinarith
            have hrew : L * ((4 / 1000 : ℝ) * (Real.log (2 * L ^ 2)) ^ 4 / L ^ 2) =
                (4 / 1000 : ℝ) * ((Real.log (2 * L ^ 2)) ^ 4 / L) := by
              field_simp [hL_pos.ne']
            rw [hrew]
            linarith
          linarith

/-! ## Section 4: Master theorem for ALL `n / 2^k ≥ 2^{48}` -/

private lemma primeCounting_le_self (m : ℕ) : Nat.primeCounting m ≤ m := by
  by_cases hm0 : m = 0
  · subst hm0; decide
  · rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hc : (Finset.filter (fun x => Nat.Prime x) (Finset.range (m + 1))).card ≤
        (Finset.Icc 2 m).card := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, by omega⟩
    simp only [Nat.card_Icc] at hc
    omega

private lemma light_tail_analytic {R : ℚ} (hR : (2 : ℚ) ^ 48 ≤ R)
    (hsqrt_le : Real.sqrt (R : ℝ) ≤ (1 / 1000 : ℝ) * ((R : ℝ) / Real.log (R : ℝ)))
    (hL_R13_le : Real.log (R : ℝ) * (R : ℝ) ^ ((1 : ℝ) / 3) ≤
      (1 / 10000 : ℝ) * ((R : ℝ) / Real.log (R : ℝ)))
    {Q_L : List ℕ} {M : ℝ} (hQL : IsLightQ R Q_L) (hM : ((listMax Q_L : ℕ) : ℝ) ≤ M) :
    (listSigma Q_L : ℝ) ≤ (Nat.primeCounting ⌊M⌋₊ : ℝ) +
      (3 / 1000 : ℝ) * ((R : ℝ) / Real.log (R : ℝ)) := by
  have hR_r : (2 : ℝ) ^ (48 : ℕ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set L : ℝ := Real.log (R : ℝ)
  set RL : ℝ := (R : ℝ) / L
  rcases hQL with ⟨hodd, hlen2, hw_le⟩
  set Qr := Q_L.reverse
  have hQr_len : Qr.length = Q_L.length := List.length_reverse
  have hQr_pos : 0 < Qr.length := by omega
  have hQr_pair : Qr.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hodd.1
  have hQr_odd : ∀ p ∈ Qr, p.Prime ∧ 3 ≤ p := fun p hp => hodd.2 p (List.mem_reverse.mp hp)
  have hQr_w : listW Qr = listW Q_L := by unfold listW; rw [List.prod_reverse, List.length_reverse]
  have hQr0 : Qr[0]'hQr_pos = listMax Q_L := by
    have hne : Q_L ≠ [] := by intro h; simp [h] at hlen2
    rw [listMax_eq_getLast hne]; simp [Qr, List.getElem_reverse, List.getLast_eq_getElem]
  have hQr_bd : ∀ (r : ℕ) (hr : r < Qr.length), ((Qr[r] : ℝ) / 2) ^ (r + 1) ≤ (R : ℝ) / 2 := by
    intro r hr
    have hsplit : Qr = Qr.take (r + 1) ++ Qr.drop (r + 1) := (List.take_append_drop (r + 1) Qr).symm
    have hw_sp : listW Qr = listW (Qr.take (r + 1)) * listW (Qr.drop (r + 1)) := by
      unfold listW
      conv_lhs => rw [hsplit, List.prod_append, List.length_append, pow_add, Nat.cast_mul]
      ring
    have hdrop1 : (1 : ℚ) ≤ listW (Qr.drop (r + 1)) := by
      have hodd_d : IsOddPrimeList (Qr.drop (r + 1)).reverse := by
        refine ⟨List.pairwise_reverse.mpr (hQr_pair.sublist (List.drop_sublist _ _)), ?_⟩
        intro p hp; exact hQr_odd p (List.mem_of_mem_drop (List.mem_reverse.mp hp))
      have h1 := listW_ge_three_halves_pow hodd_d
      have h2 : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ (Qr.drop (r + 1)).reverse.length :=
        one_le_pow₀ (by norm_num)
      have h3 : listW (Qr.drop (r + 1)).reverse = listW (Qr.drop (r + 1)) := by
        unfold listW; rw [List.prod_reverse, List.length_reverse]
      linarith
    have htake : ((Qr[r] : ℚ) / 2) ^ (r + 1) ≤ listW (Qr.take (r + 1)) := by
      have hlt : (Qr.take (r + 1)).length = r + 1 := by rw [List.length_take]; omega
      have hall : ∀ x ∈ Qr.take (r + 1), Qr[r] ≤ x := by
        intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.getElem_take]
        by_cases hir : i = r
        · subst hir; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hQr_pair i r (by omega) hr (by omega)
      have hprod : ∀ L : List ℕ, (∀ x ∈ L, Qr[r] ≤ x) → Qr[r] ^ L.length ≤ L.prod := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a as ih =>
          intro hg; rw [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hg a (by simp)) (ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)))
      unfold listW; rw [hlt, div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (hlt ▸ hprod _ hall)
    have hq : ((Qr[r] : ℚ) / 2) ^ (r + 1) ≤ R / 2 := by
      calc ((Qr[r] : ℚ) / 2) ^ (r + 1)
          ≤ listW (Qr.take (r + 1)) * 1 := by linarith
        _ ≤ listW (Qr.take (r + 1)) * listW (Qr.drop (r + 1)) :=
            mul_le_mul_of_nonneg_left hdrop1
              (le_of_lt (listW_pos _ (fun p hp => (hQr_odd p (List.mem_of_mem_take hp)).1.pos)))
        _ = listW Qr := hw_sp.symm
        _ = listW Q_L := hQr_w
        _ ≤ R / 2 := hw_le
    have hqr : ((((Qr[r] : ℚ) / 2) ^ (r + 1) : ℚ) : ℝ) ≤ ((R / 2 : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hqr
    exact hqr
  have hlen_le_3L : (Qr.length : ℝ) ≤ 3 * L := by
    have h1 : (3 / 2 : ℚ) ^ Q_L.length ≤ R / 2 := le_trans (listW_ge_three_halves_pow hodd) hw_le
    have h1q : (((3 / 2 : ℚ) ^ Q_L.length : ℚ) : ℝ) ≤ ((R / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h1q
    have h1r : (3 / 2 : ℝ) ^ Qr.length ≤ (R : ℝ) := by rw [hQr_len]; linarith
    have hlog := Real.log_le_log (by positivity) h1r
    rw [Real.log_pow] at hlog
    have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
      have h := sub_div_le_log_div (a := 2) (b := 3) (by norm_num) (by norm_num)
      linarith
    nlinarith
  have hlist_sum : ∀ L : List ℕ, (L.map iota).sum =
      ∑ r ∈ Finset.range L.length, iota (L.getD r 0) := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
      have h0 : (a :: as).getD 0 0 = a := rfl
      have hs : ∀ i, (a :: as).getD (i + 1) 0 = as.getD i 0 := fun _ => rfl
      simp only [h0, hs]; omega
  have hsig_eq : listSigma Q_L = iota (listMax Q_L) +
      ∑ r ∈ Finset.Ico 1 Qr.length, iota (Qr.getD r 0) := by
    have hrev : listSigma Q_L = (Qr.map iota).sum := by
      unfold listSigma; rw [List.map_reverse, List.sum_reverse]
    rw [hrev, hlist_sum Qr]
    have hrange : Finset.range Qr.length = insert 0 (Finset.Ico 1 Qr.length) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hget0 : Qr.getD 0 0 = Qr[0]'hQr_pos := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hQr_pos, Option.getD_some]
    rw [hget0, hQr0]
  rw [hsig_eq, Nat.cast_add]
  apply add_le_add
  · have hfl : listMax Q_L ≤ ⌊M⌋₊ := Nat.le_floor hM
    have h1 : iota (listMax Q_L) ≤ Nat.primeCounting ⌊M⌋₊ := by
      unfold iota; exact le_trans (Nat.sub_le _ _) (Nat.monotone_primeCounting hfl)
    exact_mod_cast h1
  · have hIco : Finset.Ico 1 Qr.length = insert 1 (Finset.Ico 2 Qr.length) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_sum]
    have hr1_lt : 1 < Qr.length := by omega
    have hget1 : Qr.getD 1 0 = Qr[1]'hr1_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1_lt, Option.getD_some]
    have hterm1 : (iota (Qr.getD 1 0) : ℝ) ≤ (15 / 10 : ℝ) * Real.sqrt (R : ℝ) := by
      rw [hget1]
      have hi : iota (Qr[1]'hr1_lt) ≤ Qr[1]'hr1_lt := by
        unfold iota; exact le_trans (Nat.sub_le _ _) (primeCounting_le_self _)
      have hsq := hQr_bd 1 hr1_lt
      have hq2 : ((Qr[1]'hr1_lt : ℝ)) ^ 2 ≤ 2 * (R : ℝ) := by
        rw [div_pow] at hsq; norm_num at hsq; linarith
      have hq_le : (Qr[1]'hr1_lt : ℝ) ≤ Real.sqrt (2 * (R : ℝ)) := Real.le_sqrt_of_sq_le hq2
      rw [Real.sqrt_mul (by norm_num)] at hq_le
      have hsq2 : Real.sqrt 2 ≤ 15 / 10 := by
        rw [show (15 / 10 : ℝ) = Real.sqrt ((15 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hir : (iota (Qr[1]'hr1_lt) : ℝ) ≤ (Qr[1]'hr1_lt : ℝ) := by exact_mod_cast hi
      nlinarith [Real.sqrt_nonneg (R : ℝ)]
    have hterm2 : ∑ r ∈ Finset.Ico 2 Qr.length, (iota (Qr.getD r 0) : ℝ) ≤
        (6 : ℝ) * (L * (R : ℝ) ^ ((1 : ℝ) / 3)) := by
      have hsum : ∑ r ∈ Finset.Ico 2 Qr.length, (iota (Qr.getD r 0) : ℝ) ≤
          ∑ _r ∈ Finset.Ico 2 Qr.length, 2 * (R : ℝ) ^ ((1 : ℝ) / 3) := by
        apply Finset.sum_le_sum
        intro r hr
        simp only [Finset.mem_Ico] at hr
        have hgetr : Qr.getD r 0 = Qr[r]'hr.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr.2, Option.getD_some]
        rw [hgetr]
        have hi : iota (Qr[r]'hr.2) ≤ Qr[r]'hr.2 := by
          unfold iota; exact le_trans (Nat.sub_le _ _) (primeCounting_le_self _)
        have hq3_ge : ((Qr[r]'hr.2 : ℝ) / 2) ^ 3 ≤ ((Qr[r]'hr.2 : ℝ) / 2) ^ (r + 1) := by
          have h32 : (1 : ℝ) ≤ (Qr[r]'hr.2 : ℝ) / 2 := by
            have : (3 : ℝ) ≤ (Qr[r]'hr.2 : ℝ) := by
              exact_mod_cast (hQr_odd _ (List.getElem_mem hr.2)).2
            linarith
          exact pow_le_pow_right₀ h32 (by omega)
        have hq3 : ((Qr[r]'hr.2 : ℝ)) ^ 3 ≤ 4 * (R : ℝ) := by
          have h := le_trans hq3_ge (hQr_bd r hr.2)
          rw [div_pow] at h; norm_num at h; linarith
        have hq_le : (Qr[r]'hr.2 : ℝ) ≤ 2 * (R : ℝ) ^ ((1 : ℝ) / 3) := by
          by_contra hgt
          have hlt : 2 * (R : ℝ) ^ ((1 : ℝ) / 3) < (Qr[r]'hr.2 : ℝ) := by linarith
          have hc := pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)
          rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ ((1 : ℝ) / 3)) 3,
            ← Real.rpow_mul (le_of_lt hR_pos)] at hc
          norm_num at hc; linarith
        have hir : (iota (Qr[r]'hr.2) : ℝ) ≤ (Qr[r]'hr.2 : ℝ) := by exact_mod_cast hi
        linarith
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum
      have hc_le : ((Qr.length - 2 : ℕ) : ℝ) ≤ 3 * L := by
        have : ((Qr.length - 2 : ℕ) : ℝ) ≤ (Qr.length : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith
      calc ∑ r ∈ Finset.Ico 2 Qr.length, (iota (Qr.getD r 0) : ℝ)
          ≤ ((Qr.length - 2 : ℕ) : ℝ) * (2 * (R : ℝ) ^ ((1 : ℝ) / 3)) := hsum
        _ ≤ (3 * L) * (2 * (R : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = 6 * (L * (R : ℝ) ^ ((1 : ℝ) / 3)) := by ring
    change (iota (Qr.getD 1 0) : ℝ) + ∑ r ∈ Finset.Ico 2 Qr.length, (iota (Qr.getD r 0) : ℝ) ≤
      (3 / 1000 : ℝ) * RL
    change Real.sqrt (R : ℝ) ≤ (1 / 1000 : ℝ) * RL at hsqrt_le
    change L * (R : ℝ) ^ ((1 : ℝ) / 3) ≤ (1 / 10000 : ℝ) * RL at hL_R13_le
    have hRL_nn : 0 ≤ RL := div_nonneg (le_of_lt hR_pos)
      (Real.log_nonneg (by norm_num at hR_r ⊢; linarith))
    linarith

private lemma card_heavy_smallV_analytic {R : ℚ} (s : Finset (List ℕ))
    (hs : ∀ Q ∈ s, IsHeavyQ R Q) :
    ((s.filter (fun Q => listV Q < 4)).card : ℝ) ≤ 6 * Real.sqrt (R : ℝ) := by
  have hcov : s.filter (fun Q => listV Q < 4) ⊆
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
      intro h; have := congrArg List.length h
      rw [List.length_dropLast, List.length_nil] at this; have := hQH.2.1; omega
    have hcases := listW_lt_four_cases (isOddPrimeList_dropLast hQH.1) hdl_ne hVlt
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hcases with h | h | h | h | h | h
    · left; left; left; left; left; exact ⟨hQs, h⟩
    · left; left; left; left; right; exact ⟨hQs, h⟩
    · left; left; left; right; exact ⟨hQs, h⟩
    · left; left; right; exact ⟨hQs, h⟩
    · left; right; exact ⟨hQs, h⟩
    · right; exact ⟨hQs, h⟩
  have hpref : ∀ S : List ℕ, (s.filter (fun Q => Q.dropLast = S)).card ≤ ⌊Real.sqrt (R : ℝ)⌋₊ := by
    intro S
    have hinj : Set.InjOn listMax ((s.filter (fun Q => Q.dropLast = S)) : Set (List ℕ)) := by
      intro Q₁ h₁ Q₂ h₂ heq
      have h1s := (Finset.mem_filter.mp h₁).1; have h2s := (Finset.mem_filter.mp h₂).1
      have h1d := (Finset.mem_filter.mp h₁).2; have h2d := (Finset.mem_filter.mp h₂).2
      have h1ne : Q₁ ≠ [] := by intro h; have := (hs Q₁ h1s).2.1; simp [h] at this
      have h2ne : Q₂ ≠ [] := by intro h; have := (hs Q₂ h2s).2.1; simp [h] at this
      rw [← List.dropLast_append_getLast h1ne, ← List.dropLast_append_getLast h2ne,
        h1d, h2d, ← listMax_eq_getLast h1ne, ← listMax_eq_getLast h2ne, heq]
    have hmaps : Set.MapsTo listMax ((s.filter (fun Q => Q.dropLast = S)) : Set (List ℕ))
        (Finset.Icc 1 ⌊Real.sqrt (R : ℝ)⌋₊ : Set ℕ) := by
      intro Q hQ
      have hQs := (Finset.mem_filter.mp hQ).1
      have hQH := hs Q hQs
      have hne : Q ≠ [] := by intro h; have := hQH.2.1; simp [h] at this
      have hP3 : 3 ≤ listMax Q := (hQH.1.2 _ (listMax_mem hne)).2
      have hVge := listV_ge_three_halves hQH.1 hQH.2.1
      have hP2 : (listMax Q : ℚ) ^ 2 ≤ R := by
        have := mul_le_mul_of_nonneg_right hVge (sq_nonneg (listMax Q : ℚ))
        linarith [hQH.2.2, sq_nonneg (listMax Q : ℚ)]
      have hP_le : (listMax Q : ℝ) ≤ Real.sqrt (R : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast hP2)
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by omega, Nat.le_floor hP_le⟩
    have hc := Finset.card_le_card_of_injOn listMax hmaps hinj
    simpa [Nat.card_Icc] using hc
  have htot : (s.filter (fun Q => listV Q < 4)).card ≤ 6 * ⌊Real.sqrt (R : ℝ)⌋₊ := by
    have h1 := Finset.card_le_card hcov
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
    have := hpref [3]; have := hpref [5]; have := hpref [7]
    have := hpref [3, 3]; have := hpref [3, 5]; have := hpref [3, 3, 3]
    omega
  have hfl : (⌊Real.sqrt (R : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (R : ℝ) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have htot_r : ((s.filter (fun Q => listV Q < 4)).card : ℝ) ≤ 6 * (⌊Real.sqrt (R : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast htot
  linarith

/-- Main Section 8 theorem: for all `n, k : ℕ` with `(2 : ℚ)^48 ≤ n / 2^k`,
`χ(G(n, k)) ≤ π(⌊n / 2^k⌋) + 1` (0 sorry, 0 native_decide, 0 external hypotheses). -/
theorem analytic_tail_ge_2pow48 {n k : ℕ}
    (hlo : (2 : ℚ) ^ 48 ≤ (n : ℚ) / (2 : ℚ) ^ k) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by
  set R : ℚ := (n : ℚ) / (2 : ℚ) ^ k
  set Rnat : ℕ := n / 2 ^ k
  have hR_r : (2 : ℝ) ^ (48 : ℕ) ≤ (R : ℝ) := by exact_mod_cast hlo
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  set L : ℝ := Real.log (R : ℝ)
  have hL_ge : (33.27 : ℝ) ≤ L := by
    have h1 : Real.log ((2 : ℝ) ^ (48 : ℕ)) ≤ L := Real.log_le_log (by positivity) hR_r
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    norm_num at *; linarith
  have hL_pos : 0 < L := by linarith
  set RL : ℝ := (R : ℝ) / L
  have hRL_pos : 0 < RL := div_pos hR_pos hL_pos
  -- Elementary growth bounds for `R ≥ 2^{48}`
  have hR18_ge : (64 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 : ((2 : ℝ) ^ (48 : ℕ)) ^ ((1 : ℝ) / 8) ≤ (R : ℝ) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) hR_r (by norm_num)
    rw [← Real.rpow_natCast (2 : ℝ) 48, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hL_le_8R18 : L ≤ 8 * (R : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 : Real.log ((R : ℝ) ^ ((1 : ℝ) / 8)) ≤ (R : ℝ) ^ ((1 : ℝ) / 8) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR_pos _)
    rw [Real.log_rpow hR_pos] at h1
    linarith
  have hsqrt_le : Real.sqrt (R : ℝ) ≤ (1 / 1000 : ℝ) * RL := by
    dsimp only [RL]
    rw [← mul_div_assoc, le_div_iff₀ hL_pos, Real.sqrt_eq_rpow]
    have h1 : (R : ℝ) ^ ((1 : ℝ) / 2) * L ≤ 8 * (R : ℝ) ^ ((5 : ℝ) / 8) := by
      have hm := mul_le_mul_of_nonneg_left hL_le_8R18 (Real.rpow_nonneg (le_of_lt hR_pos) ((1 : ℝ) / 2))
      have hadd : (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 8) = (R : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [← Real.rpow_add hR_pos]; norm_num
      linarith
    have h2 : (R : ℝ) ^ ((5 : ℝ) / 8) * (R : ℝ) ^ ((3 : ℝ) / 8) = (R : ℝ) := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hR38 : (64 : ℝ) ^ (3 : ℕ) ≤ (R : ℝ) ^ ((3 : ℝ) / 8) := by
      have := pow_le_pow_left₀ (by norm_num) hR18_ge 3
      rw [← Real.rpow_natCast ((R : ℝ) ^ ((1 : ℝ) / 8)) 3, ← Real.rpow_mul (le_of_lt hR_pos)] at this
      norm_num at this ⊢; exact this
    have h3 : (R : ℝ) ^ ((5 : ℝ) / 8) ≤ (R : ℝ) / (64 ^ (3 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]
      calc (R : ℝ) ^ ((5 : ℝ) / 8) * 64 ^ 3
          ≤ (R : ℝ) ^ ((5 : ℝ) / 8) * (R : ℝ) ^ ((3 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_left hR38 (by positivity)
        _ = (R : ℝ) := h2
    linarith [show (8 : ℝ) / 64 ^ 3 ≤ 1 / 1000 by norm_num,
      show 8 * ((R : ℝ) / (64 ^ (3 : ℕ) : ℝ)) = (8 / 64 ^ 3 : ℝ) * (R : ℝ) by ring]
  have hL_R13_le : L * (R : ℝ) ^ ((1 : ℝ) / 3) ≤ (1 / 10000 : ℝ) * RL := by
    dsimp only [RL]
    rw [← mul_div_assoc, le_div_iff₀ hL_pos]
    have hL2 : L ^ 2 ≤ 64 * (R : ℝ) ^ ((1 : ℝ) / 4) := by
      have := pow_le_pow_left₀ (le_of_lt hL_pos) hL_le_8R18 2
      rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ ((1 : ℝ) / 8)) 2,
        ← Real.rpow_mul (le_of_lt hR_pos)] at this
      norm_num at this; exact this
    have hprod : (R : ℝ) ^ ((1 : ℝ) / 4) * (R : ℝ) ^ ((1 : ℝ) / 3) = (R : ℝ) ^ ((7 : ℝ) / 12) := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hR512 : (2 : ℝ) ^ (20 : ℕ) ≤ (R : ℝ) ^ ((5 : ℝ) / 12) := by
      have h1 : ((2 : ℝ) ^ (48 : ℕ)) ^ ((5 : ℝ) / 12) ≤ (R : ℝ) ^ ((5 : ℝ) / 12) :=
        Real.rpow_le_rpow (by positivity) hR_r (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ) 48, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1 ⊢; exact h1
    have h712 : (R : ℝ) ^ ((7 : ℝ) / 12) ≤ (R : ℝ) / (2 : ℝ) ^ (20 : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (R : ℝ) ^ ((7 : ℝ) / 12) * (2 : ℝ) ^ 20
          ≤ (R : ℝ) ^ ((7 : ℝ) / 12) * (R : ℝ) ^ ((5 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hR512 (by positivity)
        _ = (R : ℝ) := by rw [← Real.rpow_add hR_pos]; norm_num
    have h1 : L * (R : ℝ) ^ ((1 : ℝ) / 3) * L ≤ 64 * (R : ℝ) ^ ((7 : ℝ) / 12) := by
      have : L * (R : ℝ) ^ ((1 : ℝ) / 3) * L = L ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 3) := by ring
      rw [this, ← hprod]
      have hm := mul_le_mul_of_nonneg_right hL2 (Real.rpow_nonneg (le_of_lt hR_pos) ((1 : ℝ) / 3))
      linarith
    have h2 : (64 : ℝ) / (2 : ℝ) ^ (20 : ℕ) ≤ 1 / 10000 := by norm_num
    calc L * (R : ℝ) ^ ((1 : ℝ) / 3) * L
        ≤ 64 * ((R : ℝ) / (2 : ℝ) ^ (20 : ℕ)) := le_trans h1 (mul_le_mul_of_nonneg_left h712 (by norm_num))
      _ = ((64 : ℝ) / (2 : ℝ) ^ (20 : ℕ)) * (R : ℝ) := by ring
      _ ≤ (1 / 10000 : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_right h2 (le_of_lt hR_pos)
  -- Lower bound on `B = π(n / 2^k)`
  have hRnat_le_R : (Rnat : ℝ) ≤ (R : ℝ) := by
    have h1 : (Rnat : ℚ) ≤ R := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
      exact_mod_cast Nat.div_mul_le_self n (2 ^ k)
    exact_mod_cast h1
  have hR_lt_Rnat1 : (R : ℝ) - 1 < (Rnat : ℝ) := by
    have h2k : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have h1 : n < (Rnat + 1) * 2 ^ k := by
      dsimp only [Rnat]
      have := Nat.lt_div_mul_add (a := n) h2k; linarith
    have h2 : R < (Rnat : ℚ) + 1 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)]
      exact_mod_cast h1
    have h3 : (R : ℝ) < (Rnat : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hRnat_ge_1e8 : (100000000 : ℝ) ≤ (Rnat : ℝ) := by
    have : (2 : ℝ) ^ (48 : ℕ) - 1 ≥ 100000000 := by norm_num
    linarith
  have hB_lo : (920 / 1000 : ℝ) * RL ≤ (Nat.primeCounting (n / 2 ^ k) : ℝ) := by
    change (920 / 1000 : ℝ) * ((R : ℝ) / L) ≤ (Nat.primeCounting Rnat : ℝ)
    rw [← mul_div_assoc]
    have hcheb := pi_lower_1e8 hRnat_ge_1e8
    rw [Nat.floor_natCast] at hcheb
    have hlog_le : Real.log (Rnat : ℝ) ≤ L := Real.log_le_log (by linarith) hRnat_le_R
    have hlog_pos : 0 < Real.log (Rnat : ℝ) := Real.log_pos (by linarith)
    have h1 : (921 / 1000 : ℝ) * (Rnat : ℝ) / L ≤ (921 / 1000 : ℝ) * (Rnat : ℝ) / Real.log (Rnat : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
    have h2 : (920 / 1000 : ℝ) * (R : ℝ) ≤ (921 / 1000 : ℝ) * (Rnat : ℝ) := by
      have : (2 : ℝ) ^ (48 : ℕ) ≥ 10000 := by norm_num
      linarith
    exact le_trans (div_le_div_of_nonneg_right h2 (le_of_lt hL_pos)) (le_trans h1 hcheb)
  -- Bound `beta = π(⌊√(n / 2^k)⌋) + 1 ≤ (2 / 1000) * RL`
  have hbeta_le : ((Nat.primeCounting (Nat.sqrt (n / 2 ^ k)) + 1 : ℕ) : ℝ) ≤ (2 / 1000 : ℝ) * RL := by
    change ((Nat.primeCounting (Nat.sqrt Rnat) + 1 : ℕ) : ℝ) ≤ (2 / 1000 : ℝ) * RL
    have h1 : Nat.primeCounting (Nat.sqrt Rnat) ≤ Nat.sqrt Rnat := primeCounting_le_self _
    have h2 : (Nat.sqrt Rnat : ℝ) ≤ Real.sqrt (R : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have : (Nat.sqrt Rnat) ^ 2 ≤ Rnat := by rw [sq]; exact Nat.sqrt_le Rnat
      exact le_trans (by exact_mod_cast this) hRnat_le_R
    have h1_le : (1 : ℝ) ≤ (1 / 1000 : ℝ) * RL := by
      have : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num at hR_r ⊢; linarith)
      linarith
    push_cast
    have h1r : (Nat.primeCounting (Nat.sqrt Rnat) : ℝ) ≤ (Nat.sqrt Rnat : ℝ) := by exact_mod_cast h1
    linarith
  -- Define two-threshold `G = ⌊0.822 * RL⌋₊` and `C = ⌊0.319 * RL⌋₊`
  set G : ℕ := ⌊(822 / 1000 : ℝ) * RL⌋₊
  set C : ℕ := ⌊(319 / 1000 : ℝ) * RL⌋₊
  have hpi_2R3 : (Nat.primeCounting ⌊2 * (R : ℝ) / 3⌋₊ : ℝ) ≤ (816 / 1000 : ℝ) * RL := by
    have hge : (100000000 : ℝ) ≤ 2 * (R : ℝ) / 3 := by
      have : (2 : ℝ) ^ (48 : ℕ) ≥ 300000000 := by norm_num
      linarith
    have hup := pi_upper_1e8 hge
    have hlog_lo : (984 / 1000 : ℝ) * L ≤ Real.log (2 * (R : ℝ) / 3) := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) hR_pos.ne']
      have hlog32 : Real.log 3 - Real.log 2 ≤ 1 / 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        rw [Real.log_div (by norm_num) (by norm_num)] at h; linarith
      have hL_eq : Real.log (R : ℝ) = L := rfl
      linarith
    have hstep : (1203 / 1000 : ℝ) * (2 * (R : ℝ) / 3) / Real.log (2 * (R : ℝ) / 3) ≤
        (1203 / 1000 : ℝ) * (2 * (R : ℝ) / 3) / ((984 / 1000 : ℝ) * L) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_lo
    have hrew : (1203 / 1000 : ℝ) * (2 * (R : ℝ) / 3) / ((984 / 1000 : ℝ) * L) =
        ((1203 * 2 / (3 * 984) : ℝ)) * RL := by dsimp only [RL]; ring
    have hcoef : (1203 * 2 / (3 * 984) : ℝ) ≤ 816 / 1000 := by norm_num
    calc (Nat.primeCounting ⌊2 * (R : ℝ) / 3⌋₊ : ℝ)
        ≤ ((1203 * 2 / (3 * 984) : ℝ)) * RL := by rw [← hrew]; exact le_trans hup hstep
      _ ≤ (816 / 1000 : ℝ) * RL := mul_le_mul_of_nonneg_right hcoef (le_of_lt hRL_pos)
  have hpi_R4 : (Nat.primeCounting ⌊(R : ℝ) / 4⌋₊ : ℝ) ≤ (314 / 1000 : ℝ) * RL := by
    have hge : (100000000 : ℝ) ≤ (R : ℝ) / 4 := by
      have : (2 : ℝ) ^ (48 : ℕ) ≥ 400000000 := by norm_num
      linarith
    have hup := pi_upper_1e8 hge
    have hlog_lo : (958 / 1000 : ℝ) * L ≤ Real.log ((R : ℝ) / 4) := by
      rw [Real.log_div hR_pos.ne' (by norm_num)]
      have hlog4 : Real.log 4 < 1.39 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; norm_num at *; linarith
      have hL_eq : Real.log (R : ℝ) = L := rfl
      linarith
    have hstep : (1203 / 1000 : ℝ) * ((R : ℝ) / 4) / Real.log ((R : ℝ) / 4) ≤
        (1203 / 1000 : ℝ) * ((R : ℝ) / 4) / ((958 / 1000 : ℝ) * L) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_lo
    have hrew : (1203 / 1000 : ℝ) * ((R : ℝ) / 4) / ((958 / 1000 : ℝ) * L) =
        ((1203 / (4 * 958) : ℝ)) * RL := by dsimp only [RL]; ring
    have hcoef : (1203 / (4 * 958) : ℝ) ≤ 314 / 1000 := by norm_num
    calc (Nat.primeCounting ⌊(R : ℝ) / 4⌋₊ : ℝ)
        ≤ ((1203 / (4 * 958) : ℝ)) * RL := by rw [← hrew]; exact le_trans hup hstep
      _ ≤ (314 / 1000 : ℝ) * RL := mul_le_mul_of_nonneg_right hcoef (le_of_lt hRL_pos)
  have hC_lt_G : C < G := by
    have hRL_ge : (1000 : ℝ) ≤ RL := by
      have : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num at hR_r ⊢; linarith)
      linarith [hsqrt_le]
    have h1 : (C : ℝ) ≤ (319 / 1000 : ℝ) * RL := Nat.floor_le (by positivity)
    have h2 : (822 / 1000 : ℝ) * RL - 1 < (G : ℝ) := Nat.sub_one_lt_floor _
    have hlt : (C : ℝ) < (G : ℝ) := by linarith
    exact_mod_cast hlt
  have hR_ge2 : 2 * 2 ^ k ≤ n := by
    have h1 : (2 : ℚ) ≤ R := le_trans (by norm_num) hlo
    have hmul : (2 : ℚ) * (2 : ℚ) ^ k ≤ (n : ℚ) :=
      (le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k)).mp h1
    exact_mod_cast hmul
  let T : List ℕ → ℕ := fun Q => if listV Q < 4 then G else C
  apply fourClass_upper_of_kfree n k hR_ge2 T
  · -- `hlight`
    intro Q_L hQL
    have hmax_q : (listMax Q_L : ℚ) ≤ 2 * R / 3 := listMax_le_two_thirds_of_isLightQ (R := R) hQL
    have hmax : ((listMax Q_L : ℕ) : ℝ) ≤ 2 * (R : ℝ) / 3 := by exact_mod_cast hmax_q
    have hsig : (listSigma Q_L : ℝ) ≤ (Nat.primeCounting ⌊2 * (R : ℝ) / 3⌋₊ : ℝ) + (3 / 1000 : ℝ) * RL :=
      light_tail_analytic hlo hsqrt_le hL_R13_le hQL hmax
    have hle : ((Nat.primeCounting (Nat.sqrt (n / 2 ^ k)) + 1 + listSigma Q_L : ℕ) : ℝ) ≤
        (Nat.primeCounting (n / 2 ^ k) : ℝ) := by
      push_cast at hbeta_le ⊢
      linarith [hbeta_le, hsig, hpi_2R3, hB_lo]
    exact_mod_cast hle
  · -- `hT_light`
    intro Q_H hQH Q_L hQL hmax_le
    dsimp only [T]
    split_ifs with hV4
    · have hmax_q : (listMax Q_L : ℚ) ≤ 2 * R / 3 := listMax_le_two_thirds_of_isLightQ (R := R) hQL
      have hmax : ((listMax Q_L : ℕ) : ℝ) ≤ 2 * (R : ℝ) / 3 := by exact_mod_cast hmax_q
      have hsig : (listSigma Q_L : ℝ) ≤ (Nat.primeCounting ⌊2 * (R : ℝ) / 3⌋₊ : ℝ) + (3 / 1000 : ℝ) * RL :=
        light_tail_analytic hlo hsqrt_le hL_R13_le hQL hmax
      apply Nat.le_floor
      push_cast at hbeta_le ⊢
      linarith [hbeta_le, hsig, hpi_2R3]
    · have hVge4 : (4 : ℚ) ≤ listV Q_H := by linarith
      have hmax : ((listMax Q_L : ℕ) : ℝ) ≤ (R : ℝ) / 4 := by
        have h1 : R / listV Q_H ≤ R / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hVge4
        have h2 : (listMax Q_L : ℚ) ≤ R / 4 := le_trans hmax_le h1
        exact_mod_cast h2
      have hsig : (listSigma Q_L : ℝ) ≤ (Nat.primeCounting ⌊(R : ℝ) / 4⌋₊ : ℝ) + (3 / 1000 : ℝ) * RL :=
        light_tail_analytic hlo hsqrt_le hL_R13_le hQL hmax
      apply Nat.le_floor
      push_cast at hbeta_le ⊢
      linarith [hbeta_le, hsig, hpi_R4]
  · -- `hT_core`
    intro Q_H hQH
    dsimp only [T]
    split_ifs with hV4
    · have hVge : (3 / 2 : ℚ) ≤ listV Q_H := listV_ge_three_halves hQH.1 hQH.2.1
      have hfl_le : Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H) ≤ ⌊2 * (R : ℝ) / 3⌋₊ := by
        apply Nat.le_floor
        have h1 : R / listV Q_H ≤ 2 * R / 3 := by
          calc R / listV Q_H ≤ R / (3 / 2 : ℚ) :=
                div_le_div_of_nonneg_left (by linarith) (by norm_num) hVge
            _ = 2 * R / 3 := by ring
        have h2 : (Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H) : ℚ) ≤ 2 * R / 3 :=
          le_trans (Nat.floor_le (by have := listV_pos hQH.1; positivity)) h1
        exact_mod_cast h2
      have hpi : (Nat.primeCounting (Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H)) : ℝ) ≤
          (Nat.primeCounting ⌊2 * (R : ℝ) / 3⌋₊ : ℝ) := by
        exact_mod_cast Nat.monotone_primeCounting hfl_le
      apply Nat.le_floor; linarith [hpi, hpi_2R3]
    · have hVge4 : (4 : ℚ) ≤ listV Q_H := by linarith
      have hfl_le : Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H) ≤ ⌊(R : ℝ) / 4⌋₊ := by
        apply Nat.le_floor
        have h1 : R / listV Q_H ≤ R / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hVge4
        have h2 : (Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H) : ℚ) ≤ R / 4 :=
          le_trans (Nat.floor_le (by have := listV_pos hQH.1; positivity)) h1
        exact_mod_cast h2
      have hpi : (Nat.primeCounting (Nat.floor (((n : ℚ) / (2 : ℚ) ^ k) / listV Q_H)) : ℝ) ≤
          (Nat.primeCounting ⌊(R : ℝ) / 4⌋₊ : ℝ) := by
        exact_mod_cast Nat.monotone_primeCounting hfl_le
      apply Nat.le_floor; linarith [hpi, hpi_R4]
  · -- `hT_comp`
    intro Q_H _
    dsimp only [T]
    have hcomp_le : (Nat.primeCounting (Nat.sqrt (n / 2 ^ k)) : ℝ) ≤ (2 / 1000 : ℝ) * RL := by
      push_cast at hbeta_le; linarith
    split_ifs
    · apply Nat.le_floor; linarith
    · apply Nat.le_floor; linarith
  · -- `hHall`
    intro s hs Q₀ _
    dsimp only [T]
    by_cases hV0 : listV Q₀ < 4
    · simp only [hV0, ↓reduceIte]
      have hsub : s.filter (fun Q => G ≤ if listV Q < 4 then G else C) ⊆
          s.filter (fun Q => listV Q < 4) := by
        intro Q hQ; simp only [Finset.mem_filter] at hQ ⊢
        refine ⟨hQ.1, ?_⟩
        by_contra hnot; have hle := hQ.2; simp only [hnot, ↓reduceIte] at hle; omega
      have hsmallA := card_heavy_smallV_analytic s hs
      have hG_le : (G : ℝ) ≤ (822 / 1000 : ℝ) * RL := Nat.floor_le (by positivity)
      have hc_le : ((s.filter (fun Q => G ≤ if listV Q < 4 then G else C)).card : ℝ) ≤
          6 * Real.sqrt (R : ℝ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) hsmallA
      have hsum_le : ((s.filter (fun Q => G ≤ if listV Q < 4 then G else C)).card : ℝ) + (G : ℝ) ≤
          (Nat.primeCounting (n / 2 ^ k) : ℝ) := by
        linarith [hc_le, hsqrt_le, hG_le, hB_lo]
      have hnat : (s.filter (fun Q => G ≤ if listV Q < 4 then G else C)).card + G ≤
          Nat.primeCounting (n / 2 ^ k) := by exact_mod_cast hsum_le
      omega
    · simp only [hV0, ↓reduceIte]
      have hs_le : (s.card : ℝ) ≤ (600 / 1000 : ℝ) * RL := by
        have h := card_heavy_le_analytic hlo s hs
        rwa [mul_div_assoc] at h
      have hC_le : (C : ℝ) ≤ (319 / 1000 : ℝ) * RL := Nat.floor_le (by positivity)
      have hc_le : ((s.filter (fun Q => C ≤ if listV Q < 4 then G else C)).card : ℝ) ≤ (s.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      have hsum_le : ((s.filter (fun Q => C ≤ if listV Q < 4 then G else C)).card : ℝ) + (C : ℝ) ≤
          (Nat.primeCounting (n / 2 ^ k) : ℝ) := by linarith
      have hnat : (s.filter (fun Q => C ≤ if listV Q < 4 then G else C)).card + C ≤
          Nat.primeCounting (n / 2 ^ k) := by exact_mod_cast hsum_le
      omega

end GcdOmegaGraphChromaticNumber.AnalyticTail
