# Chromatic number pi(n/2^k) + 1 on {1, ..., n} (n >= 1, k >= 0) for the graph joining distinct x and y when gcd(x, y) has exactly k prime factors counted with multiplicity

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

- **S. Mutharasu, N. Mohamed Rilwan, M. K. Angel Jebitha, and T. Tamizh Chelvam**, *"On generalized coprime graphs"* (`https://doi.org/10.7508/ijmsi.2014.02.001`) — Theorems 3.1 and 3.2 give `ω = χ = π(n) + 1` for the generalized coprime graph `CP(n, A)` with `A = {1}`. For `n ≥ 1`, `chromaticNumber_eq_zero` formalizes the chromatic equality, and `chromaticNumber_eq` extends it to all `k ≥ 0`. For `k = 0` and `n ≥ 2`, `scaled_clique` exhibits a clique of the stated size. The paper also gives `π(n) + 2` for `A = {1, 2}` and `n >= 4`.
- **S. Sriram, P. Veeramallan, and A. David Christopher**, *"A Generalised Coprime Graph—Revisited"* (`https://ijagt.dvpublication.com/upload/A_Generalised.pdf`) — Theorems 3.8 and 3.9 give `ω(G(n, {1})) = π(n) + 1`. For `n ≥ 2` and `k = 0`, `scaled_clique` exhibits a clique of this size. For `2 · 2^k ≤ n`, it adapts the construction by scaling 1 and the primes up to `n / 2^k` by `2^k`. This gives the large-ratio case of `chromaticNumber_lower`.
- **W. Klotz and T. Sander**, *"Some properties of unitary Cayley graphs"* (`https://doi.org/10.37236/963`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Unitary Cayley graphs `X_n` and gcd-graphs `X_n(D)` on `Z_n` (defined by difference `gcd(x - y, n)` rather than endpoint `gcd(x, y)`), chromatic number `chi(X_n) = lpf(n)`.
- **P. Dusart**, *"Estimates of some functions over primes without R.H."* (`https://arxiv.org/abs/1002.0442`, preprint, 2010) — Full text read (`arXiv:1002.0442v1`); non-required background context on explicit prime-counting bounds without RH cited in Section 6 of the companion paper.
- **A. E. Caicedo, T. A. C. Chartier, and P. P. Pach**, *"Coloring the n-smooth numbers with n colors"* (`https://arxiv.org/abs/1902.00446`, *Electronic Journal of Combinatorics* 28 (2021), no. 1, #P1.34) — Full text read (`arXiv:1902.00446v2`); related arithmetic graph-coloring background cited in the companion paper.
- **J. Grytczuk**, *"From the 1-2-3 Conjecture to the Riemann Hypothesis"* (`https://arxiv.org/abs/2003.02887`, preprint, 2020) — Full text read (`arXiv:2003.02887v1`); background survey including related arithmetic graph coloring cited in the companion paper.
- **T. Bohman and F. Peng**, *"Coprime mappings and lonely runners"* (`https://arxiv.org/abs/2109.09860`, `https://doi.org/10.1112/mtk.12131`, preprint 2021; *Mathematika* 68 (2022), no. 3, 784–804) — Full text of `arXiv:2109.09860v1` read (journal version not read); background reference on coprime mappings cited in the companion paper.
- **P. Erdős and G. N. Sárközy**, *"On cycles in the coprime graph of integers"* ([doi:10.37236/1323](https://doi.org/10.37236/1323), *Electronic Journal of Combinatorics* 4 (1997), no. 2, #R8, 11 pp.) — Full text read; classical coprime graph on `{1, ..., n}` (`k = 0` specialization `G(n, 0)`).
- **R. Ahlswede and L. H. Khachatrian**, *"On extremal sets without coprimes"* ([doi:10.4064/aa-66-1-89-99](https://doi.org/10.4064/aa-66-1-89-99), *Acta Arithmetica* 66 (1994), no. 1, 89–99) — Full text read; extremal coprime-free subsets of `{1, ..., n}`, dual to coprime-graph colouring bounds.
- **P. L. Tchebichef (Chebyshev)**, *"Mémoire sur les nombres premiers"* (`https://www.numdam.org/item/JMPA_1852_1_17__366_0/`, *Journal de Mathématiques Pures et Appliquées* (1) 17 (1852), 366–390) — Full text read (Numdam open-access scan). In `ChebyshevCore.lean`, `chebS_eq_sum_psi` gives the weighted expansion of Chebyshev’s 30-identity for `x ≥ 0`. The bounds `psi_sub_div_six_le_chebS` and `chebS_le_psi` for `x ≥ 0` lead to the prime-counting estimates in `Chebyshev.lean`.
- **H. G. Diamond**, *"Elementary methods in the study of the distribution of prime numbers"* ([doi:10.1090/S0273-0979-1982-15057-1](https://doi.org/10.1090/S0273-0979-1982-15057-1), *Bulletin of the American Mathematical Society (N.S.)* 7 (1982), no. 3, 553–589) — Full text read; exposition of Chebyshev's 30-identity constants and Sylvester's refinements (pp. 555, 562–563).
- **J. B. Rosser and L. Schoenfeld**, *"Approximate formulas for some functions of prime numbers"* ([doi:10.1215/ijm/1255631807](https://doi.org/10.1215/ijm/1255631807), *Illinois Journal of Mathematics* 6 (1962), no. 1, 64–94) — Primary scan pp. 69–70 inspected (Theorem 1, Corollary 1, Corollary 1 to Theorem 8). The written proof of `chromaticNumber_eq` uses Corollary 1, (3.5) and (3.6), as RS1 and RS2 in C7 and C8. In `hc_block_upper` and `analytic_tail_ge_2pow48`, Lean replaces those bounds with `pi_lower_524288`, `pi_upper_524288`, `pi_lower_1e8` and `pi_upper_1e8` derived from Chebyshev’s identity.
- **N. Frantzikinakis, O. Klurman, and J. Moreira**, *"Partition regularity of Pythagorean pairs"* ([arXiv:2309.10636](https://arxiv.org/abs/2309.10636), *Forum Math. Pi* 13 (2025), e5) — Inspected in the shared initial prior-work search log while screening unrelated arithmetic-colouring candidates; does not address gcd-Omega graphs.
- **R. Xiao**, *"Quantitative lower bound for Pythagorean pairs in boxes of prime powers"* ([arXiv:2610.20311](https://arxiv.org/abs/2610.20311), preprint, 2026) — Inspected in the shared initial prior-work search log while screening unrelated arithmetic-colouring candidates; does not address gcd-Omega graphs.
- Zhicheng Du, Wenji Xi, Zhuo Deng, Lan Ma, "Prime Certificates for Exact Vertex-Coprime Ramsey Numbers" ([arXiv:2605.26815](https://arxiv.org/abs/2605.26815)).
- Jing Zhang, Yuan Li, "Uniformly Prime Graphs: A Comprehensive Study" ([arXiv:2612.00979](https://arxiv.org/abs/2612.00979)).
- Bilal Ahmad Rather, Hilal A. Ganie, "On some structural properties of a divisor graph" ([doi:10.1051/ro/2025030](https://doi.org/10.1051/ro/2025030)).
- Sanjoy Kalita, "On the graphical representation of an integer" ([doi:10.1142/s2811007226500185](https://doi.org/10.1142/s2811007226500185)).
- Mohamed Rilwan N, Mohamed Sameema M, Roobin Oli A, "Non-Coprime Graph of Integers" ([doi:10.14445/22315373/ijmtt-v66i2p513](https://doi.org/10.14445/22315373/ijmtt-v66i2p513)).
- Mohamed Jorf, Brahim Boudine, Lahcen Oukhtite, "Coprime divisors graphs and their coloring parameters" ([doi:10.47443/dml.2024.045](https://doi.org/10.47443/dml.2024.045)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. This describes the pre-submission snapshot. See PALOMAR-2026-12-07-000007 for the registered version. This build records no independent replay.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
