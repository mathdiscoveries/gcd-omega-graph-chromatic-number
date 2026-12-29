/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber

/-!
# Sanity tests and kernel-bound hypothesis-satisfiability witnesses (`GcdOmegaGraphChromaticNumber.Sanity`)

Affirmative and negative definition tests for every custom core identifier
(`graph`, `scaledClique`, `coprimeColour`), a planted multiplicity-vs-distinct mutant check,
and exact kernel-bound hypothesis-satisfiability witnesses (`∃ ..., True`) for all 6 frozen theorems in
`Challenge.lean` / `Graph.lean`.

Attribution: AI systems built and directed by Tyler B. Hughes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber.Sanity

/-! ## Affirmative and negative definition tests for `graph`, `scaledClique`, `coprimeColour` -/

/-- The edge between 4 and 8 counts the repeated factor 2 in their gcd (`Ω(4) = 2`). -/
theorem repeated_factor_edge : (graph 8 2).Adj ⟨3, by decide⟩ ⟨7, by decide⟩ := by
  have h4 : (4 : ℕ).primeFactorsList.length = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.primeFactorsList_pow]
    simp
  exact ⟨by decide, h4⟩

/-- Negative test: 4 and 8 are NOT adjacent in `G(8, 1)` since `Ω(gcd(4, 8)) = 2 ≠ 1`. -/
theorem repeated_factor_not_one : ¬ (graph 8 1).Adj ⟨3, by decide⟩ ⟨7, by decide⟩ := by
  have h4 : (4 : ℕ).primeFactorsList.length = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.primeFactorsList_pow]
    simp
  exact fun h => (by decide : (2 : ℕ) ≠ 1) (h4.symm.trans h.2)

/-- Affirmative coprime edge (`k = 0`): `gcd(2, 3) = 1` has `Ω(1) = 0`. -/
theorem coprime_edge : (graph 3 0).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ :=
  ⟨by decide, by change (Nat.primeFactorsList 1).length = 0; simp⟩

/-- Negative test: `G(1, 0)` has no self-loop. -/
theorem no_loop : ¬ (graph 1 0).Adj ⟨0, by decide⟩ ⟨0, by decide⟩ := fun h => h.1 rfl

/-- Labels 2, 4 and 6 correspond to indices 1, 3 and 5 in `Fin 8`.
This test checks the cardinality of `scaledClique 8 1`. -/
theorem clique_at_eight : (scaledClique 8 1).card = 3 := by decide

/-- Inclusive prime endpoint test: `scaledClique 6 1` includes `6 = 2 * 3`, matching `π(6 / 2^1) + 1 = 3`. -/
theorem clique_inclusive_prime_endpoint :
    (scaledClique 6 1).card = Nat.primeCounting (6 / 2 ^ 1) + 1 := by decide

/-- Negative test: `8 = 2 * 4` is not in `scaledClique 8 1` because `4` is composite. -/
theorem composite_not_in_scaledClique : ⟨7, by decide⟩ ∉ scaledClique 8 1 := by decide

/-- Affirmative test: `coprimeColour` maps `1 ↦ 0`, `2 ↦ 1`, `9 ↦ 2` (`minFac 9 = 3`, `π(3) = 2`). -/
theorem coprimeColour_values :
    coprimeColour 1 = 0 ∧ coprimeColour 2 = 1 ∧ coprimeColour 9 = 2 := by
  have hm2 : (2 : ℕ).minFac = 2 := Nat.Prime.minFac_eq Nat.prime_two
  have hm9 : (9 : ℕ).minFac = 3 := by
    have hpr := Nat.minFac_prime (by decide : (9 : ℕ) ≠ 1)
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ 9)
    have hd := Nat.minFac_dvd 9
    have hge := hpr.two_le
    have hne2 : (9 : ℕ).minFac ≠ 2 := by intro h; rw [h] at hd; exact (by decide : ¬ (2 ∣ 9)) hd
    omega
  simp only [coprimeColour, hm2, hm9]
  decide

/-- Negative test: `coprimeColour 9 ≠ 1`. -/
theorem coprimeColour_neg : coprimeColour 9 ≠ 1 := by
  rw [coprimeColour_values.2.2]
  decide

/-- Planted mutant using distinct prime factors `ω` (`primeFactors.card`) instead of `Ω`
(`primeFactorsList.length`); explicitly disagrees with `graph 8 2` on `(4, 8)`. -/
def distinctFactorMutantAdj (x y : Fin 8) : Prop :=
  x ≠ y ∧ (Nat.gcd (x.val + 1) (y.val + 1)).primeFactors.card = 2

theorem mutant_omega_vs_distinct_rejected :
    (graph 8 2).Adj ⟨3, by decide⟩ ⟨7, by decide⟩ ∧
    ¬ distinctFactorMutantAdj ⟨3, by decide⟩ ⟨7, by decide⟩ := by
  refine ⟨repeated_factor_edge, ?_⟩
  intro h
  have hcard : (4 : ℕ).primeFactors.card = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.primeFactors_pow 2 (by decide),
      Nat.prime_two.primeFactors]
    simp
  exact (by decide : (1 : ℕ) ≠ 2) (hcard.symm.trans h.2)

/-! ## Exact kernel-bound hypothesis-satisfiability witnesses for all 6 frozen theorems -/

theorem chromaticNumber_eq_nonvacuous :
    ∃ (n _k : ℕ), ∃ (_hn : 1 ≤ n), True :=
  ⟨6, 1, by decide, trivial⟩

theorem coprimeColour_proper_nonvacuous :
    ∃ (n : ℕ), ∃ (_hn : 1 ≤ n), True :=
  ⟨6, by decide, trivial⟩

theorem small_ratio_nonvacuous :
    ∃ (n k : ℕ), ∃ (_hn : 1 ≤ n), ∃ (_small : n < 2 * 2 ^ k), True :=
  ⟨3, 1, by decide, by decide, trivial⟩

theorem scaled_clique_nonvacuous :
    ∃ (n k : ℕ), ∃ (_large : 2 * 2 ^ k ≤ n), True :=
  ⟨8, 1, by decide, trivial⟩

theorem chromaticNumber_lower_nonvacuous :
    ∃ (n _k : ℕ), ∃ (_hn : 1 ≤ n), True :=
  ⟨8, 1, by decide, trivial⟩

theorem plateau_scaling_nonvacuous :
    ∃ (q K : ℕ), ∃ (_prime : q.Prime), ∃ (_scale : 2 ^ K * q ≤ 3 ^ K),
    ∃ (_colour : ((graph (2 ^ K * q - 1) K).induce
      {x | ∃ y, (graph (2 ^ K * q - 1) K).Adj x y}).Colorable (Nat.primeCounting (q - 1) + 1)),
    ∃ (n k : ℕ), ∃ (_hn : 1 ≤ n), ∃ (_lt : n < 2 ^ k * q), True := by
  refine ⟨2, 2, Nat.prime_two, by decide, ?_, 1, 0, by decide, by decide, trivial⟩
  have hbot : graph (2 ^ 2 * 2 - 1) 2 = ⊥ :=
    (small_ratio (2 ^ 2 * 2 - 1) 2 (by decide) (by decide)).1
  refine ⟨⟨fun _ => ⟨0, by decide⟩, ?_⟩⟩
  intro x y hxy
  exact False.elim ((congrFun (congrFun (congrArg SimpleGraph.Adj hbot) x.1) y.1).mp hxy)

end GcdOmegaGraphChromaticNumber.Sanity
