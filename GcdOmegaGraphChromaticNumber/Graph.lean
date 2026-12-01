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

end GcdOmegaGraphChromaticNumber
