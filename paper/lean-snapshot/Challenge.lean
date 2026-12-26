/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Factors

set_option autoImplicit false

@[expose] public section

namespace GcdOmegaGraphChromaticNumber

/-- Vertex i represents the positive integer i+1. -/
def graph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (Nat.gcd (x.val+1) (y.val+1)).primeFactorsList.length = k
  symm := ⟨fun x y h => ⟨h.1.symm, (congrArg (fun t : ℕ => t.primeFactorsList.length) (Nat.gcd_comm (y.val+1) (x.val+1))).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The scaled copy of 1 and the scaled primes within the vertex interval. -/
def scaledClique (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => x.val+1 = 2^k ∨
    (2^k ∣ x.val+1 ∧ ((x.val+1)/2^k).Prime)

/-- The least-prime-factor colouring of the coprime graph. -/
def coprimeColour (x : ℕ) : ℕ := if x=1 then 0 else Nat.primeCounting x.minFac

/-- C. The exact chromatic number for all positive sizes and nonnegative k. -/
theorem chromaticNumber_eq (n k : ℕ) (hn : 1 ≤ n) :
    (graph n k).chromaticNumber = ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) := by sorry

/-- C0. Both the palette bound and properness for the specified colouring. -/
theorem coprimeColour_proper (n : ℕ) (_hn : 1 ≤ n) :
    (∀ x : Fin n, coprimeColour (x.val + 1) ≤ Nat.primeCounting n) ∧
    ∀ x y : Fin n, (graph n 0).Adj x y → coprimeColour (x.val + 1) ≠ coprimeColour (y.val + 1) := by sorry

/-- C1. The small-ratio graph is edgeless and needs exactly one colour. -/
theorem small_ratio (n k : ℕ) (hn : 1 ≤ n) (small : n < 2 * 2 ^ k) :
    graph n k = ⊥ ∧ (graph n k).chromaticNumber = 1 ∧ Nat.primeCounting (n / 2 ^ k) = 0 := by sorry

/-- C2. The explicit clique has the claimed cardinality whenever R≥2. -/
theorem scaled_clique (n k : ℕ) (large : 2 * 2 ^ k ≤ n) :
    (graph n k).IsClique (scaledClique n k : Set (Fin n)) ∧
    (scaledClique n k).card = Nat.primeCounting (n / 2 ^ k) + 1 := by sorry

/-- C2. The lower bound also applies in the edgeless range. -/
theorem chromaticNumber_lower (n k : ℕ) (hn : 1 ≤ n) :
    ((Nat.primeCounting (n / 2 ^ k) + 1 : ℕ) : ℕ∞) ≤ (graph n k).chromaticNumber := by sorry

/-- C3. Colouring the nonisolated vertices of the maximal plateau graph
suffices for every size and exponent below that prime threshold. -/
theorem plateau_scaling (q K : ℕ) (prime : q.Prime) (scale : 2 ^ K * q ≤ 3 ^ K)
    (colour : ((graph (2 ^ K * q - 1) K).induce
      {x | ∃ y, (graph (2 ^ K * q - 1) K).Adj x y}).Colorable (Nat.primeCounting (q - 1) + 1))
    (n k : ℕ) (hn : 1 ≤ n) (lt : n < 2 ^ k * q) :
    (graph n k).chromaticNumber ≤ ((Nat.primeCounting (q - 1) + 1 : ℕ) : ℕ∞) := by sorry

end GcdOmegaGraphChromaticNumber
