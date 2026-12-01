/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.PrimeSieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Section 8 Finite Certificates: Pure-kernel Euler product and tail bounds up to `D0 = 524,288`

Certifies exact rational upper bounds on:
- `F1(x) = ∏_{3 ≤ p ≤ x} p / (p - 2)`
- `F34(x) = ∏_{3 ≤ p ≤ x} (1 - (2 / p)^{3/4})⁻¹`
- `S34(x) = ∑_{3 ≤ p ≤ x} (F34(p) - 1) / p^{3/2}`
- `tail1Fin a b = ∑_{a < p ≤ b} F1(p) / p^2`

at `x ∈ {2000, 10000, D0 = 524,288}` via:
1. Exact odd-prime scan on `[3, 2000]` (302 primes), and
2. 44 geometric `piFast` blocks covering `(2000, 524288]` using `powCeil` (binary exponentiation).

Total `decide +kernel` runtime is `< 0.2s`, zero `sorry`, zero `native_decide`.

Attribution: AI research agents built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.AnalyticTail

open GcdOmegaGraphChromaticNumber.PrimeSieve

/-! ## Section 1: Exact mathematical definitions -/

def oddPrimesLe (x : ℕ) : Finset ℕ := (Finset.Icc 3 x).filter Nat.Prime

noncomputable def F1 (x : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLe x, (p : ℝ) / ((p : ℝ) - 2)

noncomputable def F34 (x : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLe x, (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹

noncomputable def S34 (x : ℕ) : ℝ :=
  ∑ p ∈ oddPrimesLe x, (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2)

noncomputable def tail1Fin (a b : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, F1 p / (p : ℝ) ^ 2

private lemma real_one_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma real_prod_le_const_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ c) : ∏ i ∈ s, f i ≤ c ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h1 := hle a (Finset.mem_insert_self a s)
    have h10 := h0 a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have hprod0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hc0 : 0 ≤ c := le_trans h10 h1
    exact mul_le_mul h1 h2 hprod0 hc0

lemma F1_ge_one (x : ℕ) : 1 ≤ F1 x := by
  unfold F1
  apply real_one_le_prod
  intro p hp
  have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  rw [one_le_div (by linarith)]
  linarith

lemma F1_mono {a b : ℕ} (hab : a ≤ b) : F1 a ≤ F1 b := by
  unfold F1
  have hsub : oddPrimesLe a ⊆ oddPrimesLe b := by
    intro p hp
    simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hab⟩, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ p ∈ oddPrimesLe b \ oddPrimesLe a, (p : ℝ) / ((p : ℝ) - 2) := by
    apply real_one_le_prod
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
    have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    rw [one_le_div (by linarith)]
    linarith
  have hF1 : 0 ≤ F1 a := le_trans (by norm_num) (F1_ge_one a)
  calc F1 a = 1 * F1 a := (one_mul _).symm
    _ ≤ (∏ p ∈ oddPrimesLe b \ oddPrimesLe a, (p : ℝ) / ((p : ℝ) - 2)) * F1 a :=
        mul_le_mul_of_nonneg_right h1 hF1

lemma F34_factor_ge_one {p : ℕ} (hp3 : 3 ≤ p) :
    1 ≤ (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ := by
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlt1 : (2 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hnn : 0 ≤ (2 : ℝ) / (p : ℝ) := by positivity
  have hrp_lt1 : ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one hnn hlt1 (by norm_num)
  have hrp_nn : 0 ≤ ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hnn _
  rw [one_le_inv₀ (by linarith)]
  linarith

lemma F34_ge_one (x : ℕ) : 1 ≤ F34 x := by
  unfold F34
  apply real_one_le_prod
  intro p hp
  exact F34_factor_ge_one (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1

lemma F34_mono {a b : ℕ} (hab : a ≤ b) : F34 a ≤ F34 b := by
  unfold F34
  have hsub : oddPrimesLe a ⊆ oddPrimesLe b := by
    intro p hp
    simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hab⟩, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ p ∈ oddPrimesLe b \ oddPrimesLe a, (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ := by
    apply real_one_le_prod
    intro p hp
    exact F34_factor_ge_one (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
  have hF : 0 ≤ F34 a := le_trans (by norm_num) (F34_ge_one a)
  calc F34 a = 1 * F34 a := (one_mul _).symm
    _ ≤ _ * F34 a := mul_le_mul_of_nonneg_right h1 hF

lemma F1_split {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    F1 b = F1 a * ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 2) := by
  unfold F1
  have hdisj : Disjoint (oddPrimesLe a) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : oddPrimesLe b = oddPrimesLe a ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [oddPrimesLe, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h3, hb⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h3, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
    · rintro (⟨⟨h3, hpa⟩, hp⟩ | ⟨⟨hpa, hb⟩, hp⟩)
      · exact ⟨⟨h3, le_trans hpa hab⟩, hp⟩
      · exact ⟨⟨by omega, hb⟩, hp⟩
  rw [hunion, Finset.prod_union hdisj]

lemma F34_split {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    F34 b = F34 a * ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime,
      (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ := by
  unfold F34
  have hdisj : Disjoint (oddPrimesLe a) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : oddPrimesLe b = oddPrimesLe a ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [oddPrimesLe, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h3, hb⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h3, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
    · rintro (⟨⟨h3, hpa⟩, hp⟩ | ⟨⟨hpa, hb⟩, hp⟩)
      · exact ⟨⟨h3, le_trans hpa hab⟩, hp⟩
      · exact ⟨⟨by omega, hb⟩, hp⟩
  rw [hunion, Finset.prod_union hdisj]

lemma S34_split {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    S34 b = S34 a + ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
      (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2) := by
  unfold S34
  have hdisj : Disjoint (oddPrimesLe a) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : oddPrimesLe b = oddPrimesLe a ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [oddPrimesLe, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h3, hb⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h3, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
    · rintro (⟨⟨h3, hpa⟩, hp⟩ | ⟨⟨hpa, hb⟩, hp⟩)
      · exact ⟨⟨h3, le_trans hpa hab⟩, hp⟩
      · exact ⟨⟨by omega, hb⟩, hp⟩
  rw [hunion, Finset.sum_union hdisj]

lemma tail1Fin_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    tail1Fin a c = tail1Fin a b + tail1Fin b c := by
  unfold tail1Fin
  have hdisj : Disjoint ((Finset.Ioc a b).filter Nat.Prime) ((Finset.Ioc b c).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : (Finset.Ioc a c).filter Nat.Prime =
      (Finset.Ioc a b).filter Nat.Prime ∪ (Finset.Ioc b c).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨ha, hc⟩, hp⟩
      by_cases hpb : p ≤ b
      · exact Or.inl ⟨⟨ha, hpb⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hc⟩, hp⟩
    · rintro (⟨⟨ha, hpb⟩, hp⟩ | ⟨⟨hpb, hc⟩, hp⟩)
      · exact ⟨⟨ha, le_trans hpb hbc⟩, hp⟩
      · exact ⟨⟨lt_of_le_of_lt hab hpb, hc⟩, hp⟩
  rw [hunion, Finset.sum_union hdisj]

lemma card_primes_Ioc (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hpc : ∀ n : ℕ, Nat.primeCounting n = ((Finset.Iic n).filter Nat.Prime).card := by
    intro n
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Iic]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hpc b, hpc a]
  have hsub : (Finset.Iic a).filter Nat.Prime ⊆ (Finset.Iic b).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨le_trans hp.1 hab, hp.2⟩
  have hsdiff : (Finset.Ioc a b).filter Nat.Prime =
      (Finset.Iic b).filter Nat.Prime \ (Finset.Iic a).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨ha, hb⟩, hp⟩; exact ⟨⟨hb, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨hb, hp⟩, hnot⟩
      refine ⟨⟨?_, hb⟩, hp⟩
      by_contra hle; exact hnot ⟨by omega, hp⟩
  rw [hsdiff, Finset.card_sdiff_of_subset hsub]

/-! ## Section 2: Fixed-point scaled integer arithmetic (`S = 10^9`, `U = 10^5`) -/

def S_scale : ℕ := 1000000000
def U_scale : ℕ := 100000

def mulCeil (x y : ℕ) : ℕ := (x * y + S_scale - 1) / S_scale

def powCeilGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, res => res
  | fuel + 1, base, e, res =>
    if e == 0 then res
    else
      let res' := if e % 2 == 1 then mulCeil res base else res
      let e' := e / 2
      let base' := if e' == 0 then base else mulCeil base base
      powCeilGo fuel base' e' res'

def powCeil (base e : ℕ) : ℕ := powCeilGo 20 base e S_scale

private lemma mulCeil_spec (x y : ℕ) :
    ((x : ℝ) / (S_scale : ℝ)) * ((y : ℝ) / (S_scale : ℝ)) ≤ ((mulCeil x y : ℕ) : ℝ) / (S_scale : ℝ) := by
  have hS : (0 : ℝ) < (S_scale : ℝ) := by unfold S_scale; norm_num
  have hS_nat : 0 < S_scale := by decide
  rw [← mul_div_mul_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
  have hdiv : x * y ≤ mulCeil x y * S_scale := by
    unfold mulCeil
    have := Nat.lt_div_mul_add (a := x * y + S_scale - 1) hS_nat
    omega
  have hq : ((x * y : ℕ) : ℝ) ≤ ((mulCeil x y * S_scale : ℕ) : ℝ) := by exact_mod_cast hdiv
  push_cast at hq
  nlinarith

private lemma powCeilGo_spec : ∀ (fuel base e res : ℕ),
    e < 2 ^ fuel →
    ((res : ℝ) / (S_scale : ℝ)) * ((base : ℝ) / (S_scale : ℝ)) ^ e ≤
      ((powCeilGo fuel base e res : ℕ) : ℝ) / (S_scale : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro base e res he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powCeilGo]
  | succ fuel ih =>
    intro base e res he
    unfold powCeilGo
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      set res' := if e % 2 == 1 then mulCeil res base else res
      set e' := e / 2
      set base' := if e' == 0 then base else mulCeil base base
      have he'_lt : e' < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hrec := ih base' e' res' he'_lt
      have hstep : ((res : ℝ) / (S_scale : ℝ)) * ((base : ℝ) / (S_scale : ℝ)) ^ e ≤
          ((res' : ℝ) / (S_scale : ℝ)) * ((base' : ℝ) / (S_scale : ℝ)) ^ e' := by
        have hdecomp : e = 2 * e' + e % 2 := by dsimp only [e']; omega
        have hres_le : ((res : ℝ) / S_scale) * ((base : ℝ) / S_scale) ^ (e % 2) ≤ (res' : ℝ) / S_scale := by
          dsimp only [res']
          rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
          · simp [h0]
          · simp only [h1, beq_self_eq_true, ↓reduceIte, pow_one]
            exact mulCeil_spec res base
        have hbase_le : (((base : ℝ) / S_scale) ^ 2) ^ e' ≤ ((base' : ℝ) / S_scale) ^ e' := by
          dsimp only [base']
          by_cases he'0 : e' = 0
          · simp [he'0]
          · simp only [beq_false_of_ne he'0, Bool.false_eq_true, ↓reduceIte]
            apply pow_le_pow_left₀ (by positivity)
            rw [sq]; exact mulCeil_spec base base
        calc ((res : ℝ) / S_scale) * ((base : ℝ) / S_scale) ^ e
            = ((res : ℝ) / S_scale) * ((base : ℝ) / S_scale) ^ (e % 2) *
                (((base : ℝ) / S_scale) ^ 2) ^ e' := by
              conv_lhs => rw [hdecomp, pow_add, pow_mul]
              ring
          _ ≤ ((res' : ℝ) / S_scale) * (((base : ℝ) / S_scale) ^ 2) ^ e' :=
              mul_le_mul_of_nonneg_right hres_le (by positivity)
          _ ≤ ((res' : ℝ) / S_scale) * ((base' : ℝ) / S_scale) ^ e' :=
              mul_le_mul_of_nonneg_left hbase_le (by positivity)
      exact le_trans hstep hrec

private lemma powCeil_spec {base e : ℕ} (he : e < 2 ^ 20) :
    ((base : ℝ) / (S_scale : ℝ)) ^ e ≤ ((powCeil base e : ℕ) : ℝ) / (S_scale : ℝ) := by
  have h := powCeilGo_spec 20 base e S_scale he
  have hS : (S_scale : ℝ) / (S_scale : ℝ) = 1 := div_self (by unfold S_scale; norm_num)
  rw [hS, one_mul] at h
  exact h

private lemma ceilDiv_spec {a b c : ℕ} (hb : 0 < b) :
    ((a : ℝ) * (c : ℝ)) / (b : ℝ) ≤ (((a * c + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have hnat : a * c ≤ ((a * c + b - 1) / b) * b := by
    have := Nat.lt_div_mul_add (a := a * c + b - 1) hb
    omega
  exact_mod_cast hnat

/-- Key bridge: `8 * U_scale^4 ≤ u^4 * p^3` implies `(2/p)^{3/4} ≤ u / U_scale` and
`p^{-3/2} ≤ 1000 * u^2 / (2828 * U_scale^2)`. -/
private lemma rpow_bounds_of_u {p u : ℕ} (hp : 3 ≤ p) (hu_lt : u < U_scale)
    (hcert : 8 * U_scale ^ 4 ≤ u ^ 4 * p ^ 3) :
    ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4) ≤ (u : ℝ) / (U_scale : ℝ) ∧
    (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ ≤ (U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ) ∧
    1 / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hU_pos : (0 : ℝ) < (U_scale : ℝ) := by unfold U_scale; norm_num
  have hcert_r : (8 : ℝ) * (U_scale : ℝ) ^ 4 ≤ (u : ℝ) ^ 4 * (p : ℝ) ^ 3 := by exact_mod_cast hcert
  have h34 : ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4) ≤ (u : ℝ) / (U_scale : ℝ) := by
    have h4 : (((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ ((u : ℝ) / (U_scale : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num; linarith
    by_contra hgt
    have hlt : (u : ℝ) / (U_scale : ℝ) < ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4) := by linarith
    have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0)
    linarith
  have hinv : (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ ≤ (U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ) := by
    have hsub : ((U_scale - u : ℕ) : ℝ) = (U_scale : ℝ) - (u : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hu_lt)]
    have hpos : 0 < 1 - (u : ℝ) / (U_scale : ℝ) := by
      have : (u : ℝ) < (U_scale : ℝ) := by exact_mod_cast hu_lt
      rw [sub_pos, div_lt_one hU_pos]; exact this
    have hle : (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ ≤ (1 - (u : ℝ) / (U_scale : ℝ))⁻¹ :=
      inv_anti₀ hpos (by linarith)
    have heq : (1 - (u : ℝ) / (U_scale : ℝ))⁻¹ = (U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ) := by
      rw [hsub]; field_simp [hU_pos.ne']
    rwa [heq] at hle
  have h32 : 1 / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ (1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2) := by
    have hsq : (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) ≤
        ((1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2)) ^ (2 : ℕ) := by
      rw [div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
      norm_num
      rw [← one_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2828 : (2828 : ℝ) ^ 2 ≤ 8 * 1000 ^ 2 := by norm_num
      have hmul : (2828 * (U_scale : ℝ) ^ 2) ^ 2 = (2828 : ℝ) ^ 2 * (U_scale : ℝ) ^ 4 := by ring
      have hmul2 : (1000 * (u : ℝ) ^ 2) ^ 2 * (p : ℝ) ^ 3 = 1000 ^ 2 * ((u : ℝ) ^ 4 * (p : ℝ) ^ 3) := by ring
      rw [hmul, one_mul, hmul2]
      nlinarith [show (0 : ℝ) ≤ (U_scale : ℝ) ^ 4 by positivity]
    by_contra hgt
    have hlt : (1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2) < 1 / (p : ℝ) ^ ((3 : ℝ) / 2) := by linarith
    have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
    linarith
  exact ⟨h34, hinv, h32⟩

/-! ## Section 3: Kernel-reducible exact scan (`3..2000`) and 44-block scan (`2000..D0`) -/

/-- Binary search for smallest `u ∈ (lo, hi]` with `8 * U_scale^4 ≤ u^4 * p^3`. -/
def findUBinGo (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if 8 * U_scale ^ 4 ≤ mid ^ 4 * p ^ 3 then findUBinGo p fuel lo mid
      else findUBinGo p fuel mid hi

def findU (p : ℕ) : ℕ := findUBinGo p 18 0 U_scale

/-- Scan odd numbers `p, p+2, ..., p+2*(rem-1)` maintaining `(f1, f34, s34)` scaled by `S_scale`. -/
def scanSmallGo : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, f1, f34, s34 => some (f1, f34, s34)
  | rem + 1, p, f1, f34, s34 =>
    if isPrimeFast p then
      let u := findU p
      if decide (3 ≤ p ∧ p ≤ D0 ∧ u < U_scale ∧ 8 * U_scale ^ 4 ≤ u ^ 4 * p ^ 3 ∧ S_scale ≤ f34) then
        let f1' := (f1 * p + (p - 3)) / (p - 2)
        let f34' := (f34 * U_scale + (U_scale - u - 1)) / (U_scale - u)
        let num := (f34' - S_scale) * 1000 * u * u
        let den := 2828 * U_scale * U_scale
        let s34' := s34 + (num + den - 1) / den
        scanSmallGo rem (p + 2) f1' f34' s34'
      else none
    else
      scanSmallGo rem (p + 2) f1 f34 s34

private lemma scanSmallGo_spec : ∀ (rem p f1 f34 s34 f1End f34End s34End : ℕ),
    3 ≤ p → p % 2 = 1 → p + 2 * rem ≤ D0 + 2 →
    F1 (p - 1) ≤ (f1 : ℝ) / (S_scale : ℝ) →
    F34 (p - 1) ≤ (f34 : ℝ) / (S_scale : ℝ) →
    S34 (p - 1) ≤ (s34 : ℝ) / (S_scale : ℝ) →
    scanSmallGo rem p f1 f34 s34 = some (f1End, f34End, s34End) →
    F1 (p + 2 * rem - 1) ≤ (f1End : ℝ) / (S_scale : ℝ) ∧
    F34 (p + 2 * rem - 1) ≤ (f34End : ℝ) / (S_scale : ℝ) ∧
    S34 (p + 2 * rem - 1) ≤ (s34End : ℝ) / (S_scale : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro p f1 f34 s34 f1End f34End s34End _ _ _ hf1 hf34 hs34 h
    simp only [scanSmallGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simpa using ⟨hf1, hf34, hs34⟩
  | succ rem ih =>
    intro p f1 f34 s34 f1End f34End s34End hp3 hpodd hpD0 hf1 hf34 hs34 h
    have hp_le_D0 : p ≤ D0 := by omega
    have heven_not_prime : ¬ (p + 1).Prime := by
      intro hpr
      rcases hpr.eq_two_or_odd with h2 | ho <;> omega
    have hstep_same : oddPrimesLe (p + 1) = oddPrimesLe p := by
      ext q
      simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h3, hle⟩, hq⟩
        have hne : q ≠ p + 1 := by rintro rfl; exact heven_not_prime hq
        exact ⟨⟨h3, by omega⟩, hq⟩
      · rintro ⟨⟨h3, hle⟩, hq⟩; exact ⟨⟨h3, by omega⟩, hq⟩
    have hF1_eq : F1 (p + 1) = F1 p := by unfold F1; rw [hstep_same]
    have hF34_eq : F34 (p + 1) = F34 p := by unfold F34; rw [hstep_same]
    have hS34_eq : S34 (p + 1) = S34 p := by unfold S34; rw [hstep_same]
    have hS_pos : (0 : ℝ) < (S_scale : ℝ) := by unfold S_scale; norm_num
    unfold scanSmallGo at h
    dsimp only at h
    split_ifs at h with hpr hok
    · simp only [decide_eq_true_eq] at hok
      rcases hok with ⟨_, _, hu_lt, hcert, hf34_ge⟩
      have hp_pr : p.Prime := (isPrimeFast_iff p hp_le_D0).mp hpr
      have hIoc_p : (Finset.Ioc (p - 1) p).filter Nat.Prime = {p} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; exact ⟨⟨by omega, le_rfl⟩, hp_pr⟩
      have hF1_p : F1 p = F1 (p - 1) * ((p : ℝ) / ((p : ℝ) - 2)) := by
        rw [F1_split (a := p - 1) (b := p) (by omega) (by omega), hIoc_p, Finset.prod_singleton]
      have hF34_p : F34 p = F34 (p - 1) * (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ := by
        rw [F34_split (a := p - 1) (b := p) (by omega) (by omega), hIoc_p, Finset.prod_singleton]
      have hS34_p : S34 p = S34 (p - 1) + (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [S34_split (a := p - 1) (b := p) (by omega) (by omega), hIoc_p, Finset.sum_singleton]
      set u := findU p
      have hrb := rpow_bounds_of_u hp3 hu_lt hcert
      set f1' := (f1 * p + (p - 3)) / (p - 2)
      set f34' := (f34 * U_scale + (U_scale - u - 1)) / (U_scale - u)
      have hf1'_bd : F1 (p + 1) ≤ (f1' : ℝ) / (S_scale : ℝ) := by
        rw [hF1_eq, hF1_p]
        have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have h1 : F1 (p - 1) * ((p : ℝ) / ((p : ℝ) - 2)) ≤
            ((f1 : ℝ) / S_scale) * ((p : ℝ) / ((p : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_right hf1 (div_nonneg (by linarith) (by linarith))
        have h2 : ((f1 : ℝ) * (p : ℝ)) / ((p - 2 : ℕ) : ℝ) ≤ (f1' : ℝ) := by
          have := ceilDiv_spec (a := f1) (c := p) (b := p - 2) (by omega)
          have hsub : f1 * p + (p - 2) - 1 = f1 * p + (p - 3) := by omega
          rwa [hsub] at this
        have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hcast] at h2
        have h3 : ((f1 : ℝ) / S_scale) * ((p : ℝ) / ((p : ℝ) - 2)) =
            (((f1 : ℝ) * (p : ℝ)) / ((p : ℝ) - 2)) / S_scale := by ring
        rw [h3] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right h2 (le_of_lt hS_pos))
      have hf34'_bd : F34 (p + 1) ≤ (f34' : ℝ) / (S_scale : ℝ) := by
        rw [hF34_eq, hF34_p]
        have h1 : F34 (p - 1) * (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ ≤
            ((f34 : ℝ) / S_scale) * ((U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ)) :=
          mul_le_mul hf34 hrb.2.1 (by have := F34_factor_ge_one hp3; linarith) (by positivity)
        have h2 : ((f34 : ℝ) * (U_scale : ℝ)) / ((U_scale - u : ℕ) : ℝ) ≤ (f34' : ℝ) := by
          have := ceilDiv_spec (a := f34) (c := U_scale) (b := U_scale - u) (by omega)
          have hsub : f34 * U_scale + (U_scale - u) - 1 = f34 * U_scale + (U_scale - u - 1) := by omega
          rwa [hsub] at this
        have h3 : ((f34 : ℝ) / S_scale) * ((U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ)) =
            (((f34 : ℝ) * (U_scale : ℝ)) / ((U_scale - u : ℕ) : ℝ)) / S_scale := by ring
        rw [h3] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right h2 (le_of_lt hS_pos))
      have hf34'_ge : S_scale ≤ f34' := by
        have h1 : (1 : ℝ) ≤ (f34' : ℝ) / (S_scale : ℝ) := le_trans (F34_ge_one (p + 1)) hf34'_bd
        rw [one_le_div hS_pos] at h1
        exact_mod_cast h1
      set num := (f34' - S_scale) * 1000 * u * u
      set den := 2828 * U_scale * U_scale
      set s34' := s34 + (num + den - 1) / den
      have hs34'_bd : S34 (p + 1) ≤ (s34' : ℝ) / (S_scale : ℝ) := by
        rw [hS34_eq, hS34_p]
        have hterm : (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2) ≤
            (((num + den - 1) / den : ℕ) : ℝ) / (S_scale : ℝ) := by
          have hF34_p_le : F34 p - 1 ≤ ((f34' - S_scale : ℕ) : ℝ) / (S_scale : ℝ) := by
            rw [Nat.cast_sub hf34'_ge, sub_div, div_self hS_pos.ne']
            have := hf34'_bd; rw [hF34_eq] at this; linarith
          have h1 : (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2) =
              (F34 p - 1) * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) := by ring
          rw [h1]
          have h2 : (F34 p - 1) * (1 / (p : ℝ) ^ ((3 : ℝ) / 2)) ≤
              (((f34' - S_scale : ℕ) : ℝ) / S_scale) *
                ((1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2)) :=
            mul_le_mul hF34_p_le hrb.2.2 (by positivity) (by positivity)
          have hden_pos : 0 < den := by unfold den U_scale; decide
          have h3 : (num : ℝ) / (den : ℝ) ≤ (((num + den - 1) / den : ℕ) : ℝ) := by
            have := ceilDiv_spec (a := num) (c := 1) (b := den) hden_pos
            simpa using this
          have hrew : (((f34' - S_scale : ℕ) : ℝ) / S_scale) *
                ((1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2)) =
              ((num : ℝ) / (den : ℝ)) / S_scale := by
            dsimp only [num, den]; push_cast; ring
          rw [hrew] at h2
          exact le_trans h2 (div_le_div_of_nonneg_right h3 (le_of_lt hS_pos))
        have hsum : (s34 : ℝ) / S_scale + (((num + den - 1) / den : ℕ) : ℝ) / S_scale =
            (s34' : ℝ) / S_scale := by
          dsimp only [s34']; push_cast; ring
        linarith
      have hrec := ih (p + 2) f1' f34' s34' f1End f34End s34End
        (by omega) (by omega) (by omega)
        (by simpa [show p + 2 - 1 = p + 1 by omega] using hf1'_bd)
        (by simpa [show p + 2 - 1 = p + 1 by omega] using hf34'_bd)
        (by simpa [show p + 2 - 1 = p + 1 by omega] using hs34'_bd) h
      simpa [show p + 2 + 2 * rem - 1 = p + 2 * (rem + 1) - 1 by omega] using hrec
    · have hp_not_pr : ¬ p.Prime := fun hq => hpr ((isPrimeFast_iff p hp_le_D0).mpr hq)
      have hsame : oddPrimesLe (p + 1) = oddPrimesLe (p - 1) := by
        rw [hstep_same]
        ext q; simp only [oddPrimesLe, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h3, hle⟩, hq⟩
          have hne : q ≠ p := by rintro rfl; exact hp_not_pr hq
          exact ⟨⟨h3, by omega⟩, hq⟩
        · rintro ⟨⟨h3, hle⟩, hq⟩; exact ⟨⟨h3, by omega⟩, hq⟩
      have hf1' : F1 (p + 1) ≤ (f1 : ℝ) / S_scale := by unfold F1 at hf1 ⊢; rwa [hsame]
      have hf34' : F34 (p + 1) ≤ (f34 : ℝ) / S_scale := by unfold F34 at hf34 ⊢; rwa [hsame]
      have hs34' : S34 (p + 1) ≤ (s34 : ℝ) / S_scale := by unfold S34 at hs34 ⊢; rwa [hsame]
      have hrec := ih (p + 2) f1 f34 s34 f1End f34End s34End
        (by omega) (by omega) (by omega)
        (by simpa [show p + 2 - 1 = p + 1 by omega] using hf1')
        (by simpa [show p + 2 - 1 = p + 1 by omega] using hf34')
        (by simpa [show p + 2 - 1 = p + 1 by omega] using hs34') h
      simpa [show p + 2 + 2 * rem - 1 = p + 2 * (rem + 1) - 1 by omega] using hrec

/-- Block scan over sorted list of endpoints `a :: bs` (`a ≤ ... ≤ D0`) updating `(f1, f34, s34, tail)`. -/
def scanBlocksGo : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | _, f1, f34, s34, tail, [] => some (f1, f34, s34, tail)
  | a, f1, f34, s34, tail, b :: rest =>
    let cnt := piFast b - piFast a
    let u := findU (a + 1)
    if decide (3 ≤ a ∧ a < b ∧ b ≤ D0 ∧ cnt < 2 ^ 20 ∧ u < U_scale ∧
        8 * U_scale ^ 4 ≤ u ^ 4 * (a + 1) ^ 3) then
      let base1 := (S_scale * (a + 1) + (a - 2)) / (a - 1)
      let f1' := mulCeil f1 (powCeil base1 cnt)
      let tBlk := (f1' * cnt + (a + 1) * (a + 1) - 1) / ((a + 1) * (a + 1))
      let base34 := (S_scale * U_scale + (U_scale - u - 1)) / (U_scale - u)
      let f34' := mulCeil f34 (powCeil base34 cnt)
      let num := (f34' - S_scale) * cnt * 1000 * u * u
      let den := 2828 * U_scale * U_scale
      let s34' := s34 + (num + den - 1) / den
      scanBlocksGo b f1' f34' s34' (tail + tBlk) rest
    else none

private lemma scanBlocksGo_spec : ∀ (bs : List ℕ) (a f1 f34 s34 tail f1E f34E s34E tailE : ℕ),
    2 ≤ a →
    F1 a ≤ (f1 : ℝ) / (S_scale : ℝ) →
    F34 a ≤ (f34 : ℝ) / (S_scale : ℝ) →
    S34 a ≤ (s34 : ℝ) / (S_scale : ℝ) →
    scanBlocksGo a f1 f34 s34 tail bs = some (f1E, f34E, s34E, tailE) →
    let bEnd := bs.getLastD a
    a ≤ bEnd ∧
    F1 bEnd ≤ (f1E : ℝ) / (S_scale : ℝ) ∧
    F34 bEnd ≤ (f34E : ℝ) / (S_scale : ℝ) ∧
    S34 bEnd ≤ (s34E : ℝ) / (S_scale : ℝ) ∧
    (tail : ℝ) / (S_scale : ℝ) + tail1Fin a bEnd ≤ (tailE : ℝ) / (S_scale : ℝ) := by
  intro bs
  induction bs with
  | nil =>
    intro a f1 f34 s34 tail f1E f34E s34E tailE _ hf1 hf34 hs34 h
    simp only [scanBlocksGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hemp : tail1Fin a a = 0 := by unfold tail1Fin; simp
    simp [List.getLastD, hemp, hf1, hf34, hs34]
  | cons b rest ih =>
    intro a f1 f34 s34 tail f1E f34E s34E tailE ha2 hf1 hf34 hs34 h
    unfold scanBlocksGo at h
    dsimp only at h
    split_ifs at h with hok
    · simp only [decide_eq_true_eq] at hok
      rcases hok with ⟨ha3, hab, hbD0, hcnt20, hu_lt, hcert⟩
      have hS_pos : (0 : ℝ) < (S_scale : ℝ) := by unfold S_scale; norm_num
      set cnt := piFast b - piFast a
      have hcnt_eq : ((Finset.Ioc a b).filter Nat.Prime).card = cnt := by
        rw [card_primes_Ioc a b (le_of_lt hab), ← piFast_eq_primeCounting b hbD0,
          ← piFast_eq_primeCounting a (by omega)]
      set u := findU (a + 1)
      have hrb := rpow_bounds_of_u (p := a + 1) (by omega) hu_lt hcert
      set base1 := (S_scale * (a + 1) + (a - 2)) / (a - 1)
      set f1' := mulCeil f1 (powCeil base1 cnt)
      have hbase1_ge : ((a + 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ (base1 : ℝ) / (S_scale : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < a - 1 by omega)) hS_pos]
        have h1 := ceilDiv_spec (a := S_scale) (c := a + 1) (b := a - 1) (by omega)
        have hsub : S_scale * (a + 1) + (a - 1) - 1 = S_scale * (a + 1) + (a - 2) := by omega
        rw [hsub] at h1
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < a - 1 by omega))] at h1
        linarith
      have hf1'_bd : F1 b ≤ (f1' : ℝ) / (S_scale : ℝ) := by
        rw [F1_split ha2 (le_of_lt hab)]
        have hprod : ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 2) ≤
            (((a + 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) ^ cnt := by
          rw [← hcnt_eq]
          apply real_prod_le_const_pow
          · intro p hp
            have hpa := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpa : a + 1 ≤ p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have ha_r : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
            have hp_gt2 : (0 : ℝ) < (p : ℝ) - 2 := by
              have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
              linarith
            have ha_gt1 : (0 : ℝ) < (a : ℝ) - 1 := by
              have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
              linarith
            rw [ha_r, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ hp_gt2 ha_gt1]
            have hpa_r : (a : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpa
            linarith
        have hpow_le : (((a + 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) ^ cnt ≤
            ((powCeil base1 cnt : ℕ) : ℝ) / (S_scale : ℝ) :=
          le_trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbase1_ge cnt)
            (powCeil_spec hcnt20)
        calc F1 a * ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 2)
            ≤ ((f1 : ℝ) / S_scale) * (((powCeil base1 cnt : ℕ) : ℝ) / S_scale) :=
              mul_le_mul hf1 (le_trans hprod hpow_le)
                (Finset.prod_nonneg (fun p hp => by
                  have hpa := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
                  have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
                  exact div_nonneg (by linarith) (by linarith))) (by positivity)
          _ ≤ (f1' : ℝ) / S_scale := mulCeil_spec f1 (powCeil base1 cnt)
      set tBlk := (f1' * cnt + (a + 1) * (a + 1) - 1) / ((a + 1) * (a + 1))
      have htBlk_bd : tail1Fin a b ≤ (tBlk : ℝ) / (S_scale : ℝ) := by
        unfold tail1Fin
        have hsum : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, F1 p / (p : ℝ) ^ 2 ≤
            ∑ _p ∈ (Finset.Ioc a b).filter Nat.Prime, ((f1' : ℝ) / S_scale) / ((a + 1 : ℕ) : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hF : F1 p ≤ (f1' : ℝ) / S_scale := le_trans (F1_mono hmem.2) hf1'_bd
          have hp_ge : ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show a + 1 ≤ p by omega)) 2
          exact div_le_div₀ (by positivity) hF (by positivity) hp_ge
        rw [Finset.sum_const, nsmul_eq_mul, hcnt_eq] at hsum
        have hceil := ceilDiv_spec (a := f1') (c := cnt) (b := (a + 1) * (a + 1)) (by positivity)
        have hrew : (cnt : ℝ) * (((f1' : ℝ) / S_scale) / ((a + 1 : ℕ) : ℝ) ^ 2) =
            (((f1' : ℝ) * (cnt : ℝ)) / (((a + 1) * (a + 1) : ℕ) : ℝ)) / S_scale := by
          push_cast; ring
        rw [hrew] at hsum
        exact le_trans hsum (div_le_div_of_nonneg_right hceil (le_of_lt hS_pos))
      set base34 := (S_scale * U_scale + (U_scale - u - 1)) / (U_scale - u)
      set f34' := mulCeil f34 (powCeil base34 cnt)
      have hbase34_ge : (U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ) ≤ (base34 : ℝ) / (S_scale : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < U_scale - u by omega)) hS_pos]
        have h1 := ceilDiv_spec (a := S_scale) (c := U_scale) (b := U_scale - u) (by omega)
        have hsub : S_scale * U_scale + (U_scale - u) - 1 = S_scale * U_scale + (U_scale - u - 1) := by omega
        rw [hsub] at h1
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < U_scale - u by omega))] at h1
        linarith
      have hf34'_bd : F34 b ≤ (f34' : ℝ) / (S_scale : ℝ) := by
        rw [F34_split ha2 (le_of_lt hab)]
        have hprod : ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime,
              (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹ ≤
            ((U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ)) ^ cnt := by
          rw [← hcnt_eq]
          apply real_prod_le_const_pow
          · intro p hp
            have hpa := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have := F34_factor_ge_one (p := p) (by omega); linarith
          · intro p hp
            have hpa : a + 1 ≤ p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have h2p : (2 : ℝ) / (p : ℝ) ≤ (2 : ℝ) / ((a + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hpa)
            have hrp : ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4) ≤
                ((2 : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) h2p (by norm_num)
            have hpos : 0 < 1 - ((2 : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) := by
              have hlt : (2 : ℝ) / ((a + 1 : ℕ) : ℝ) < 1 :=
                (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 2 < a + 1 by omega))
              have := Real.rpow_lt_one (by positivity) hlt (by norm_num : (0 : ℝ) < 3 / 4)
              linarith
            exact le_trans (inv_anti₀ hpos (by linarith)) hrb.2.1
        have hpow_le : ((U_scale : ℝ) / ((U_scale - u : ℕ) : ℝ)) ^ cnt ≤
            ((powCeil base34 cnt : ℕ) : ℝ) / (S_scale : ℝ) :=
          le_trans (pow_le_pow_left₀ (by positivity) hbase34_ge cnt) (powCeil_spec hcnt20)
        calc F34 a * ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime,
              (1 - ((2 : ℝ) / (p : ℝ)) ^ ((3 : ℝ) / 4))⁻¹
            ≤ ((f34 : ℝ) / S_scale) * (((powCeil base34 cnt : ℕ) : ℝ) / S_scale) :=
              mul_le_mul hf34 (le_trans hprod hpow_le)
                (Finset.prod_nonneg (fun p hp => by
                  have hpa := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
                  have := F34_factor_ge_one (p := p) (by omega); linarith)) (by positivity)
          _ ≤ (f34' : ℝ) / S_scale := mulCeil_spec f34 (powCeil base34 cnt)
      have hf34'_ge : S_scale ≤ f34' := by
        have h1 : (1 : ℝ) ≤ (f34' : ℝ) / (S_scale : ℝ) := le_trans (F34_ge_one b) hf34'_bd
        rw [one_le_div hS_pos] at h1
        exact_mod_cast h1
      set num := (f34' - S_scale) * cnt * 1000 * u * u
      set den := 2828 * U_scale * U_scale
      set s34' := s34 + (num + den - 1) / den
      have hs34'_bd : S34 b ≤ (s34' : ℝ) / (S_scale : ℝ) := by
        rw [S34_split ha2 (le_of_lt hab)]
        have hsum : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2) ≤
            ∑ _p ∈ (Finset.Ioc a b).filter Nat.Prime,
              (((f34' - S_scale : ℕ) : ℝ) / S_scale) *
                ((1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hFp : F34 p - 1 ≤ ((f34' - S_scale : ℕ) : ℝ) / S_scale := by
            rw [Nat.cast_sub hf34'_ge, sub_div, div_self hS_pos.ne']
            have := le_trans (F34_mono hmem.2) hf34'_bd; linarith
          have hp32 : 1 / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 / ((a + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show a + 1 ≤ p by omega)) (by norm_num)
          rw [div_eq_mul_one_div]
          exact mul_le_mul hFp (le_trans hp32 hrb.2.2) (by positivity) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul, hcnt_eq] at hsum
        have hden_pos : 0 < den := by unfold den U_scale; decide
        have hceil : (num : ℝ) / (den : ℝ) ≤ (((num + den - 1) / den : ℕ) : ℝ) := by
          have h1 := ceilDiv_spec (a := num) (c := 1) (b := den) hden_pos
          rw [Nat.cast_one, mul_one, mul_one] at h1
          exact h1
        have hrew : (cnt : ℝ) * ((((f34' - S_scale : ℕ) : ℝ) / S_scale) *
              ((1000 * (u : ℝ) ^ 2) / (2828 * (U_scale : ℝ) ^ 2))) =
            ((num : ℝ) / (den : ℝ)) / S_scale := by
          dsimp only [num, den]; push_cast; ring
        rw [hrew] at hsum
        have hstep : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (F34 p - 1) / (p : ℝ) ^ ((3 : ℝ) / 2) ≤
            (((num + den - 1) / den : ℕ) : ℝ) / S_scale :=
          le_trans hsum (div_le_div_of_nonneg_right hceil (le_of_lt hS_pos))
        have hadd : (s34 : ℝ) / S_scale + (((num + den - 1) / den : ℕ) : ℝ) / S_scale =
            (s34' : ℝ) / S_scale := by
          dsimp only [s34']; push_cast; ring
        linarith
      have hrec := ih b f1' f34' s34' (tail + tBlk) f1E f34E s34E tailE
        (by omega) hf1'_bd hf34'_bd hs34'_bd h
      have hlast : (b :: rest).getLastD a = rest.getLastD b := by
        cases rest with
        | nil => rfl
        | cons _ _ => rfl
      rw [hlast]
      refine ⟨le_trans (le_of_lt hab) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      rw [tail1Fin_split (le_of_lt hab) hrec.1]
      have htail_add : ((tail + tBlk : ℕ) : ℝ) / S_scale = (tail : ℝ) / S_scale + (tBlk : ℝ) / S_scale := by
        push_cast; ring
      have hrec_tail := hrec.2.2.2.2
      rw [htail_add] at hrec_tail
      linarith

/-! ## Section 4: Concrete pure-kernel certificates (`< 0.2s` total) -/

def pts_2000_10000 : List ℕ :=
  [2240, 2508, 2808, 3144, 3521, 3943, 4416, 4945, 5538, 6202, 6946, 7779, 8712, 9757, 10000]

def pts_10000_D0 : List ℕ :=
  [11500, 13224, 15207, 17488, 20111, 23127, 26596, 30585, 35172, 40447, 46514, 53491,
   61514, 70741, 81352, 93554, 107587, 123725, 142283, 163625, 188168, 216393, 248851,
   286178, 329104, 378469, 435239, 500524, 524288]

def checkAnalyticCerts : Bool :=
  match scanSmallGo 999 3 S_scale S_scale 0 with
  | none => false
  | some (f1_2k, f34_2k, s34_2k) =>
    match scanBlocksGo 2000 f1_2k f34_2k s34_2k 0 pts_2000_10000 with
    | none => false
    | some (f1_10k, f34_10k, s34_10k, tail_2k_10k) =>
      match scanBlocksGo 10000 f1_10k f34_10k s34_10k 0 pts_10000_D0 with
      | none => false
      | some (f1_D0, f34_D0, _, tail_10k_D0) =>
        decide (
          s34_2k ≤ 37 * S_scale ∧
          s34_10k ≤ 151 * S_scale ∧
          f1_D0 ≤ 225 * S_scale ∧
          f34_D0 ≤ 6000000000 * S_scale ∧
          tail_2k_10k + tail_10k_D0 ≤ 6000000 ∧
          tail_10k_D0 ≤ 1500000)

private theorem analytic_certs_ok : checkAnalyticCerts = true := by decide +kernel

/-- Master finite certificate bundle up to `D0 = 524,288` (0 sorry, 0 external hypotheses). -/
theorem analytic_finite_bounds :
    S34 2000 ≤ 37 ∧
    S34 10000 ≤ 151 ∧
    F1 D0 ≤ 225 ∧
    F34 D0 ≤ 6000000000 ∧
    tail1Fin 2000 D0 ≤ 6 / 1000 ∧
    tail1Fin 10000 D0 ≤ 15 / 10000 := by
  have hc := analytic_certs_ok
  unfold checkAnalyticCerts at hc
  cases h1 : scanSmallGo 999 3 S_scale S_scale 0 with
  | none => simp [h1] at hc
  | some r1 =>
    rcases r1 with ⟨f1_2k, f34_2k, s34_2k⟩
    simp only [h1] at hc
    cases h2 : scanBlocksGo 2000 f1_2k f34_2k s34_2k 0 pts_2000_10000 with
    | none => simp [h2] at hc
    | some r2 =>
      rcases r2 with ⟨f1_10k, f34_10k, s34_10k, tail_2k_10k⟩
      simp only [h2] at hc
      cases h3 : scanBlocksGo 10000 f1_10k f34_10k s34_10k 0 pts_10000_D0 with
      | none => simp [h3] at hc
      | some r3 =>
        rcases r3 with ⟨f1_D0, f34_D0, s34_D0, tail_10k_D0⟩
        simp only [h3, decide_eq_true_eq] at hc
        rcases hc with ⟨hs2k, hs10k, hf1D0, hf34D0, ht2k, ht10k⟩
        have hS_pos : (0 : ℝ) < (S_scale : ℝ) := by unfold S_scale; norm_num
        have hbase_F1 : F1 2 ≤ (S_scale : ℝ) / (S_scale : ℝ) := by
          unfold F1 oddPrimesLe; simp [div_self hS_pos.ne']
        have hbase_F34 : F34 2 ≤ (S_scale : ℝ) / (S_scale : ℝ) := by
          unfold F34 oddPrimesLe; simp [div_self hS_pos.ne']
        have hbase_S34 : S34 2 ≤ ((0 : ℕ) : ℝ) / (S_scale : ℝ) := by
          unfold S34 oddPrimesLe; simp
        have hsm := scanSmallGo_spec 999 3 S_scale S_scale 0 f1_2k f34_2k s34_2k
          le_rfl (by decide) (by unfold D0; decide) hbase_F1 hbase_F34 hbase_S34 h1
        have h2000 : 3 + 2 * 999 - 1 = 2000 := by decide
        rw [h2000] at hsm
        have hb1 := scanBlocksGo_spec pts_2000_10000 2000 f1_2k f34_2k s34_2k 0
          f1_10k f34_10k s34_10k tail_2k_10k (by decide) hsm.1 hsm.2.1 hsm.2.2 h2
        have hlast1 : pts_2000_10000.getLastD 2000 = 10000 := by decide
        rw [hlast1] at hb1
        have hb2 := scanBlocksGo_spec pts_10000_D0 10000 f1_10k f34_10k s34_10k 0
          f1_D0 f34_D0 s34_D0 tail_10k_D0 (by decide) hb1.2.1 hb1.2.2.1 hb1.2.2.2.1 h3
        have hlast2 : pts_10000_D0.getLastD 10000 = D0 := by decide
        rw [hlast2] at hb2
        have ht_2k_10k : tail1Fin 2000 10000 ≤ (tail_2k_10k : ℝ) / S_scale := by
          simpa using hb1.2.2.2.2
        have ht_10k_D0 : tail1Fin 10000 D0 ≤ (tail_10k_D0 : ℝ) / S_scale := by
          simpa using hb2.2.2.2.2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · calc S34 2000 ≤ (s34_2k : ℝ) / S_scale := hsm.2.2
            _ ≤ ((37 * S_scale : ℕ) : ℝ) / S_scale :=
                div_le_div_of_nonneg_right (by exact_mod_cast hs2k) (le_of_lt hS_pos)
            _ = 37 := by push_cast; field_simp [hS_pos.ne']
        · calc S34 10000 ≤ (s34_10k : ℝ) / S_scale := hb1.2.2.2.1
            _ ≤ ((151 * S_scale : ℕ) : ℝ) / S_scale :=
                div_le_div_of_nonneg_right (by exact_mod_cast hs10k) (le_of_lt hS_pos)
            _ = 151 := by push_cast; field_simp [hS_pos.ne']
        · calc F1 D0 ≤ (f1_D0 : ℝ) / S_scale := hb2.2.1
            _ ≤ ((225 * S_scale : ℕ) : ℝ) / S_scale :=
                div_le_div_of_nonneg_right (by exact_mod_cast hf1D0) (le_of_lt hS_pos)
            _ = 225 := by push_cast; field_simp [hS_pos.ne']
        · calc F34 D0 ≤ (f34_D0 : ℝ) / S_scale := hb2.2.2.1
            _ ≤ ((6000000000 * S_scale : ℕ) : ℝ) / S_scale :=
                div_le_div_of_nonneg_right (by exact_mod_cast hf34D0) (le_of_lt hS_pos)
            _ = 6000000000 := by push_cast; field_simp [hS_pos.ne']
        · rw [tail1Fin_split (by decide : 2000 ≤ 10000) (by unfold D0; decide)]
          have hsum_le : ((tail_2k_10k + tail_10k_D0 : ℕ) : ℝ) ≤ 6000000 := by exact_mod_cast ht2k
          have hS_eq : (S_scale : ℝ) = 1000000000 := by unfold S_scale; norm_num
          push_cast at hsum_le
          have : (tail_2k_10k : ℝ) / S_scale + (tail_10k_D0 : ℝ) / S_scale ≤ 6 / 1000 := by
            rw [hS_eq]; linarith
          linarith
        · have hle : (tail_10k_D0 : ℝ) ≤ 1500000 := by exact_mod_cast ht10k
          have hS_eq : (S_scale : ℝ) = 1000000000 := by unfold S_scale; norm_num
          have : (tail_10k_D0 : ℝ) / S_scale ≤ 15 / 10000 := by rw [hS_eq]; linarith
          linarith

end GcdOmegaGraphChromaticNumber.AnalyticTail
