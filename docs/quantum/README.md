# Topological Obstructions to Reversible Quantum Interfaces

Version 1.1 — 29 December 2026 (first issued 28 December 2026). AI-generated research note.

Theorem 3 now makes explicit that the obstruction to recovery without a side message requires nonzero relative charge. The prior shared resource has the hypotheses of Theorem 6, including a receiver marginal of constant finite rank. At zero relative charge the bundles admit a unitary comparison. The proof and computational supplements are unchanged.

**Conceptual contribution and research direction.** Davide Bellucci initiated and directed the search for intrinsic higher-flow dualities in dynamically saturated landscapes of physical theories, emphasizing realistic physical models and the preservation of observable distinctions.

**Technical development and writing.** ChatGPT (OpenAI), an AI system, carried out the mathematical exploration, proof derivation, literature comparison, computational checks, experimental design and manuscript drafting and revision.

Bellucci has not independently verified the technical proofs and does not assume scholarly responsibility for their correctness. This is an AI-generated research note without an accountable scholarly author byline or independent peer review. Independent specialist scrutiny is invited. No hardware experiment, laboratory data or definitive priority certification is claimed.

## Reproduction

The LaTeX manuscript is standalone (run `pdflatex` three times on the source in a standard TeX Live installation). The Python scripts are the scoped checks from the internally audited consolidation, not independent human verification. Install the recorded dependencies with `python -m pip install -r requirements.txt`; run each script with Python 3.12 and compare its output with the corresponding log:

- `python comparison.py`: finite tests of rotation identities, rank and channel inequalities, and redundant cover counts.
- `python quantum_bound_check.py`: exact algebra and numerical checks of the quantum-memory proof.
- `python experiment.py`: interval-certified finite design-grid optimum, spectral/sign and contrast checks, and numerical design predictions. No experimental data.

All mathematical claims must be evaluated using the proofs and their hypotheses. The experiment is a prospective four-qubit digital simulation using classically sampled Gibbs weights, not a demonstration of thermalization or an optimization over physical devices. No unrestricted field-theory duality is claimed.

The manuscript is distributed under CC BY 4.0; see LICENSE-NOTE.txt. Report corrections at https://github.com/dbellucci95-tech/mathematical-research-with-ai/issues with version, page and statement number.
