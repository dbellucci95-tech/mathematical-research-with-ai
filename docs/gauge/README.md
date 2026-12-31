# Generation and invisibility of finite gauge field translations

Version 2.1 · 31 December 2026 · [Correction](Changes.md)

[Main article](Generation_and_Invisibility_of_Finite_Gauge_Field_Translations_v2.1.pdf) · [LaTeX](Generation_and_Invisibility_of_Finite_Gauge_Field_Translations_v2.1.tex) · [Supplement](Additive_Gauge_Field_Translations_and_Fibrewise_Joins_v2.1.pdf) · [LaTeX](Additive_Gauge_Field_Translations_and_Fibrewise_Joins_v2.1.tex)

**Main article.** Theorems 1.1 and 1.2 summarize the minimum topology of detection and the two sharp weight thresholds. Section 6 proves these statements for an odd prime with no restriction on the number of new fields. The scalar and full-sector measurements are distinguished in Sections 6.1 and 6.3. Proposition 6.3 gives an attained minimum for the fraction of basis states moved in a specified sector with one free field.

**Supplement.** Additive gauge field translations and fibrewise joins treats the alternative model of prescribed splittings. The main article is independent of it. Both PDFs have corresponding self-contained AMS LaTeX sources.

**Scope.** The paper concerns split finite fields with untwisted quantization on smooth closed oriented spatial slices. Simultaneous tests require a common connected slice. It bounds detection under marked changes of the field system. Increasing the number of fields changes the theory and dimension. A general physical duality or an action on extended quantum data in the original theory would require further results.

**Provenance.** These texts are AI-generated mathematical research under research direction by Davide Bellucci. ChatGPT carried out the mathematical development, computations and writing. No human author has accepted scholarly responsibility for this version. No peer review or formal verification is implied. See LICENSE-NOTE.txt for credit and terms.

## Reproduction

From an extracted copy on a system with Python 3.10 or later, run the following command.

```sh
python3 -I verify.py
```

This checks the manifest, runs nine standard-library scripts in isolated processes and compares output with the logs. The scripts use assertions, so use ordinary Python without optimization. These checks cover finite instances and are separate from the proofs.

To rebuild the PDFs with a configured TeX Live installation and Bash, run the following after verification.

```sh
bash compile.sh *.tex
```

The bibliography is included in each source. TeX dates, paths and local versions may change binary PDF identifiers. The included PDF text and structure can be compared with the rebuilt copies. No shell escape is needed.

## Finite checks

| Script | What is checked |
|---|---|
| permutation.py | Explicit symmetric group sums, every exterior matrix, signed evaluations including Bockstein boundaries, primes 3, 5 and 7, sizes 1 through 8 |
| partial.py | Coefficient extraction for designated slots over the field of three elements, 21 configurations with each relevant monomial tested |
| trace.py | Truncated lens cohomology and extremizing couplings for all weights below each odd prime through 19 |
| probes.py | Bar cohomology, primitives, rank-two obstruction and single-edge rules |
| weights.py | Block counts, the four contributions in Section 6.3 and the weight-seven versus weight-nine obstruction |
| restriction.py | Restriction kernels, generators and Bockstein exactness in small ranks |
| coordinate.py | Controlled products and explicit primitives |
| viii_planes.py | Exact restrictions to finite-field planes |
| viii_a_check.py | The appendix's binary local-system example and small-rank losses |

All test files and logs are under checks. The manifest covers every payload file except itself. The scripts do not prove the manifold surgery step or general theorems.
