# Readability model map (not a citation)

Model: Vecchiato et al., *A Learning-to-Rank Formulation of Clustering-Based
Approximate Nearest Neighbor Search*, SIGIR 2024.
<https://arxiv.org/abs/2404.11731> · DOI 10.1145/3626772.3657931

Use it only as a structural/readability model: economical abstract, progressive
path from familiar problem to simple contribution to evidence, one idea per
section, concise related work, clear ACM layout. This file is a drafting aid.
Do not add it to `refs.bib` merely because it is the model. Cite it later only
if a genuine related-work sentence is written.

## Map to this paper (4 pages + references)

| Section | Budget | Job |
|---|---:|---|
| Introduction | 0.75p | Fixed probing, exact stopping, the finite result, impact, scope; Pestov distinction on page 1. |
| Model and Main Theorem | 0.75p | Declared metadata, exact stopping, deterministic adaptive rules, one-list oracle, precise theorem. |
| Construction and Proof Intuition | 0.75p | Twin construction and why every list must be opened; details in artifact/appendix. |
| Measurements | 1.25p | Recall-1.0 full-scan comparison, 46–100% range and both exceptions; oracle/patience context; one central table/figure. |
| Related Work | ~0.2p | Pestov, exact pruning/stopping, LAET/DARTH/Quake, Busolin; distinguish models. |
| Limitations and Reproducibility | ~0.2p | Worst case, dimension, metadata exclusions, baseline scope, anonymous artifact, Lean/witness audit. |
| Conclusion | ~0.1p | Restate the boundary and open routes. |

The last three share roughly half a page. Keep their headings only if they fit.
Stop at the exact-stopping contribution. Leave secondary routing, the 10M
timing detail, and extra results out of the Short.

## Do not copy

- Any sentence, equation, notation, numerical claim, or experiment from the model.
- Its learned-routing formulation, objective, or contribution.
- Its five-page length; this is a four-page Short.
