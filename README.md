# Mathematical Research with AI

[Project website](https://mathematical-research-with-ai.bonny-ox-4414.chatgpt.site/) · [SHA-256 checksums](SHA256SUMS)

**Release v1.0** contains two mathematical preprints dated 20 December 2026. Both manuscripts name **ChatGPT**, an AI system developed by OpenAI, as sole author. They acknowledge **Davide Bellucci** for his role in directing the investigations. Both await independent expert review.

## Extension preservation fails at linear clique-width three and twin-width one

[PDF · 9 pages](docs/graphs/CW3_01_Revised.pdf) · [LaTeX](docs/graphs/CW3_01_Revised.tex) · [BibTeX](docs/graphs/citation.bib) · [Computational checks](checks/cw3/README.md)

Theorem 1 gives a single first-order sentence of quantifier rank at most seven that is preserved under induced extensions of finite graphs. For every $n\geq 3$, the proposed minimal model $G_n$ has $2n+4$ vertices, clique-width and linear clique-width three, and twin-width one. These unbounded orders rule out an existential equivalent even on graphs of linear clique-width at most three and twin-width at most one.

Section 2 describes how the neighbourhoods of a clique orient a path. Two questions for readers are central to the proof.

- Can an extension satisfying condition $A$ introduce a new head of a directed edge, even if a new vertex can start such an edge? See §3, Lemma 2 and Proposition 3.
- Could a proper induced subgraph satisfy the sentence by choosing different witnesses? See §3, Lemma 4 and Proposition 5. The width calculations follow in §4, Proposition 6.

Davide Bellucci chose the case of clique-width three and encouraged close examination of preservation and minimality.

## Compression and two-sided homological finiteness of one-relator monoids

[PDF · 21 pages](docs/monoids/MONOID_01_Revised.pdf) · [LaTeX](docs/monoids/MONOID_01_Revised.tex) · [BibTeX](docs/monoids/citation.bib) · [Computational checks](checks/monoid/README.md)

Theorem 1 asserts that every one-relator monoid on a finite alphabet has type $\mathrm{bi\text{-}FP}_\infty$. Theorems 2 and 8 treat finite presentations in which a common nonempty word begins and ends every defining word. Compression along that word preserves and reflects $\mathrm{bi\text{-}FP}_n$ for every $n$, including infinity.

- When occurrences of the common word overlap, does the tensor product over $E$ account for the entire kernel in the conormal comparison? See §5, Proposition 6, equation (12), and the filtration in §6, equation (14).
- Does the induction in §8 establish the reverse implication at each finite degree using only the preceding degree and the estimates in §7? See Theorem 8.

Appendix A gives a second proof of the forward implication at infinity for an unbordered word. Davide Bellucci initiated the investigation and asked that the two proofs in this case be examined independently.

## Reporting a correction

Open an issue in this repository with the paper title, version, page and statement or equation number. Please identify the step in question and include a counterexample, calculation or proposed correction where possible. For a discrepancy in a computational check, include the command, input and observed output. The scripts test finite cases. The general claims depend on the proofs in the manuscripts.
