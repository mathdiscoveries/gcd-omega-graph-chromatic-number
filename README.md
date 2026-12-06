# Chromatic number pi(n/2^k) + 1 on {1, ..., n} (n >= 1, k >= 0) for the graph joining x and y when gcd(x, y) has exactly k prime factors

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/gcd-omega-graph-chromatic-number
- **Repository:** https://github.com/mathdiscoveries/gcd-omega-graph-chromatic-number
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **S. Mutharasu, N. Mohamed Rilwan, M. K. Angel Jebitha, and T. Tamizh Chelvam**, *"On generalized coprime graphs"* (`https://doi.org/10.7508/ijmsi.2014.02.001`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Introduces generalized coprime graphs `CP(n, A)` (`gcd(x, y) in A`); proves `omega = chi = pi(n) + 1` for...
- **S. Sriram, P. Veeramallan, and A. David Christopher**, *"A Generalised Coprime Graph—Revisited"* (`https://ijagt.dvpublication.com/upload/A_Generalised.pdf`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Studies `G(n, M)` (`gcd(a, b) in M <= {1, ..., floor(n/2)}`); establishes degree formulas (Theorems...
- **W. Klotz and T. Sander**, *"Some properties of unitary Cayley graphs"* (`https://doi.org/10.37236/963`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Unitary Cayley graphs `X_n` and gcd-graphs `X_n(D)` on `Z_n` (defined by difference `gcd(x - y, n)` rather...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
