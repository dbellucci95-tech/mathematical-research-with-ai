# Extension preservation fails at linear clique-width three and twin-width one

Lean companion to the [four-page manuscript, version 1.3](https://mathematical-research-with-ai.bonny-ox-4414.chatgpt.site/graphs/Extension_preservation_v1.3.pdf) · 30 December 2026

One first-order sentence of quantifier rank at most seven is preserved under induced extensions on finite graphs. For every integer n ≥ 3 there is a minimal induced model on 2n + 4 vertices of clique-width three, linear clique-width three and twin-width one. The formalization also treats the positive results below these thresholds.

## Reproduce the proofs

Use Linux with Bash, Python 3, GNU coreutils, Lean 4.19.0 (6caaee842e94) and its matching Lake. The project imports Lean's bundled libraries and requires no mathlib. If using elan, install the pinned toolchain first. From the directory containing this file, run

```bash
sha256sum --quiet -c SHA256SUMS
bash scripts/check.sh
```

The check runs offline once the toolchain is installed. It builds the library from source, checks an import-only client, inspects theorem dependencies, replays declarations in the Lean kernel, tests rejection of altered claims and verifies the supplementary square calculation. The first line gives the temporary directory containing the logs. Expect the final line `Graph validation succeeded`. Running only `lake build` in Proofs omits some of these checks.

## Where to start

| Manuscript | Lean declaration |
|---|---|
| Theorem 1, the sentence and exact widths | [SC.paper_main](Proofs/GraphPaper/Paper.lean) |
| Lemma 2, the directed path | [SC.path_lemma](Proofs/GraphPaper/Path.lean) |
| Proposition 3, induced extensions | [SC.global_phi](Proofs/GraphPaper/Logic.lean) |
| Proposition 4, minimality | [SC.syntactic_minimal](Proofs/GraphPaper/Family.lean) |
| Corollary 5, sharp failures and smaller widths | [SC.paper_thresholds](Proofs/GraphPaper/Paper.lean) |

Use [the statement map](reports/GRAPH_CROSSWALK.tsv) for precise declarations and TeX lines. It refers to the [unchanged source](https://github.com/dbellucci95-tech/mathematical-research-with-ai/blob/d22489ec566f861c00d40597556319dca77fc9d4/docs/graphs/Extension_preservation_v1.3.tex). The [public client](scripts/Check.lean) uses only [GraphPaper](Proofs/GraphPaper.lean). The file [full-types.log](logs/V/final/full-types.log) records the elaborated interfaces.

The graph encoding uses a finite support in the natural numbers. The statements include the empty graph, an enumeration result for arbitrary finite carriers, expression trees for both clique-width conventions and contractions starting at equality. Proof routes can differ from those in the manuscript. The [square calculation](scripts/Square.lean) checks a particular intermediate partition used in the text.

## What was checked

The standard run compared 628 theorem records with the reference inventory and replayed 897 declarations. The square calculation has a separate inventory of 46 theorem records and 47 replayed declarations. These counts include generated declarations. The only foundational axioms found were `propext`, `Classical.choice` and `Quot.sound`. Type hashes serve as regression checks within this version of Lean.

For an optional second implementation set `LEAN4LEAN` to an absolute path to the Lean4Lean executable built at revision `f8cd3d35aef16051be87af9a13721ed1863ea1a0` and repeat the check. That run accepted the project and supplementary module against their imports. A separate attempt to check all dependencies from an empty environment with the unmodified checker stopped at `Nat.gcd`. The standard proof check does not depend on Lean4Lean.

The formal statements and their correspondence with the paper are open to scrutiny. No independent peer review or priority determination is claimed. Please [report discrepancies](https://github.com/dbellucci95-tech/mathematical-research-with-ai/issues) with the paper version, statement and Lean declaration.

## Contributions and terms

This is a supplement to an AI-generated research note. Davide Bellucci selected the clique-width-three question and requested scrutiny of the preservation and minimality arguments. ChatGPT (OpenAI) developed the mathematical arguments, manuscript, formalization and verification scripts. Bellucci has not independently verified the proofs and does not assume scholarly responsibility for their correctness. The [existing licence notice](LICENSE-NOTE.txt) applies. This supplement makes no additional grant of rights.
