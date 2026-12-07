# Refuting Conjecture 21 and Separating Policy Classes in Pandora's Box with Disappearing Boxes

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24934463.svg)](https://doi.org/10.5281/zenodo.24934463)

**Yuanhongde Wang** · December 7, 2026 · cs.GT / cs.DS · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[Read the preprint](paper/main.pdf) · [Exact results](scripts/results.txt) · [Build status](BUILD_STATUS.txt)

Adding one sure box to Example 14 makes even the better of surplus order and reservation order approach half the immediate-commitment optimum. Each order may choose its own threshold and every equal-key permutation. A finite instance gives the upper bound **136290304/221691143 < 5/8**, also with strictly positive inspection costs. The construction answers Conjecture 21 of [Nanda Kishore B, arXiv:2612.07197v1](https://arxiv.org/abs/2612.07197v1).

| Result | Where to find it in the paper |
| --- | --- |
| Sharp threshold/order ratio and rational witness | §2 |
| Exact split-list and optimum limits on unmodified Example 14 | §3 |
| Sharp ratio of optimum to Lagrangian in R and U | §4 |
| Four-box hierarchy with rational LP certificates | §5 |
| Two-type, free-inspection fixed-list ratio below 0.778 in R | §6 |
| Polynomial two-type DP and the minimum inventory for a commitment gap | §7 |

R keeps all opened rewards. U independently thins the opened rewards on continuation. The optimum in both models is adaptive. The conjecture uses the smaller optimum that must accept or discard each draw immediately.

## Reproduce the computations

From the repository root, run the standard-library Python verifier with assertions enabled.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

The verifier adapts the supplied research probe for arXiv:2612.07197v1. All instance parameters are in this repository. A successful run gives an empty diff. The verifier bounds the large finite instances using their multiplicities. For the small instances it enumerates all type words, compares two Bellman recursions, and propagates exact probability mass through optimal actions.

## Check the Lean proofs

The standalone Lake configuration pins Lean 4.33.1 and the mathlib revision used for verification. In a fresh checkout with Elan and network access, run the following from the repository root.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake update
lake exe cache get
lake env lean lean/PandoraDisappearingBoxes.lean
```

With the supplied prebuilt mathlib environment, the equivalent verification command is

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/PandoraDisappearingBoxes.lean
```

[Lean source](lean/PandoraDisappearingBoxes.lean) · [Kernel verification log](lean/verification.log)

Lean checks both four-box state tables printed in Appendix A, primal flow conservation, the objectives, all six fixed-list values per variant, and the threshold payoff. It also proves the surplus and crossing comparisons and the finite witness bound. The exponential comparison uses the exact identity `5/8 = 1 - 1/(8/3)` and the strict inequality `8/3 < exp(1)`. The asymptotic theorems and the reduction of the model to the recurrences are proved in the manuscript.

## Build the PDF

```bash
cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

The bibliography is in [references.bib](paper/references.bib). The [correspondence draft](docs/author_email_draft.md) is local.

## Citation and licenses

The manuscript source and PDF are © 2026 Yuanhongde Wang and licensed under [CC BY 4.0](paper/LICENSE). The verification code and accompanying software documentation use the [MIT License](LICENSE). Citation metadata includes a preferred citation for the preprint (Zenodo DOI: [`10.5281/zenodo.24934463`](https://doi.org/10.5281/zenodo.24934463)). [CITATION.cff](CITATION.cff) · [Zenodo metadata](.zenodo.json)
