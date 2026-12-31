# The Cost of Local Calibration in Quantum Walks with Dark Momenta

Version 1.1, 31 December 2026. [Manuscript](Hidden_Quantum_Calibration_v1.1.pdf) · [TeX](Hidden_Quantum_Calibration_v1.1.tex) · [Correction](Changes.md) · [Proposed protocol](CALIBRATION_EXPERIMENT.md).

Theorem 5.3 specifies a fixed input ensemble at the settings that supply covering arcs and permits arbitrary fixed ensembles at all extra settings. For the simple zero at period two with unknown constant determinant, the optimum is √2 − 1 and three settings are necessary and sufficient. The seven-layer schedule realizes the bound. Minimum depth is open. The protocol is a prospective calculation without laboratory data.

Use a disposable extraction and Python 3.12 with assertions enabled. The computational files and dependency list are those of the v1.0 r1 package. The manifest covers all files in the release except itself.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -m pip install -r requirements.txt
python3 -I replay_public.py
bash compile.sh Hidden_Quantum_Calibration_v1.1.tex
~~~

Inspect any numerical LOG DIFF even after successful execution. Exact certificates are checked separately. For the article use a configured TeX Live installation with AMS-LaTeX, geometry, booktabs, xcolor, graphicx and hyperref. The bibliography and figure are embedded. The build performs three passes. Local TeX versions can change PDF bytes.

Davide Bellucci initiated and directed the inquiry. ChatGPT (OpenAI) carried out the mathematical exploration, proof derivation, literature comparison, computational checks, experimental design and manuscript drafting and revision. Bellucci has not independently verified the technical proofs and does not assume scholarly responsibility for their correctness. The note has no accountable author byline or independent peer review. See LICENSE-NOTE.txt for credit and terms.

The [source register](SOURCE_REGISTER.md) and [literature comparison](CALIBRATION_NOVELTY.md) date from the first edition. Use the [version history](Changes.md) for the correction to the scope of Theorem 5.3.
