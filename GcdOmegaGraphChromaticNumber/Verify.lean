/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphChromaticNumber.Basic

/-!
# GcdOmegaGraphChromaticNumber Verification Entrypoint

Every main theorem exported by this library has its axiom footprint printed below and
restricted strictly to `{propext, Classical.choice, Quot.sound}` (`allow_native_decide: false`).
-/

#print axioms GcdOmegaGraphChromaticNumber.chromaticNumber_eq
#print axioms GcdOmegaGraphChromaticNumber.coprimeColour_proper
#print axioms GcdOmegaGraphChromaticNumber.small_ratio
#print axioms GcdOmegaGraphChromaticNumber.scaled_clique
#print axioms GcdOmegaGraphChromaticNumber.chromaticNumber_lower
#print axioms GcdOmegaGraphChromaticNumber.plateau_scaling
