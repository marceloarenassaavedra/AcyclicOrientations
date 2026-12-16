# An FPRAS for counting acyclic orientations

[Paper (PDF)](acyclic-orientations-fpras-paper.pdf) · [Theorem 1.1 in Lean](lean/AO/PaperAlgorithm.lean) · [Verification instructions](lean/README.md)

We prove that counting the acyclic orientations of an arbitrary finite undirected graph admits a fully polynomial randomized approximation scheme (FPRAS). For any rational $0 < \varepsilon \leq 1$, the algorithm estimates the count within relative error $\varepsilon$ with probability at least $3/4$.

The Lean 4 proof of [`AO.Paper.acyclic_orientations_fpras`](lean/AO/PaperAlgorithm.lean) establishes the approximation guarantee and the polynomial cost bound in the model of Section 5. Appendix A of the paper connects the main steps of the proof to their Lean declarations.

## Verify the proof

Install the [prerequisites](lean/README.md). From the root of this repository, run

```sh
cd lean
python3 verify.py
```

The first run downloads the dependencies and requires several GB of disk space. A successful run ends with

```text
VERIFIED | all modules compiled | audit passed
```
