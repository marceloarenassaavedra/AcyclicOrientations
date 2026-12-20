# An FPRAS for counting no-broken-circuit bases via weighted flags

Marcelo Arenas and María Alejandra Schild

[Paper (PDF)](nbc-bases-fpras-paper.pdf) · [Lean 4 certificate (ZIP)](lean-certificate.zip) · [Lean sources](lean/) · [Verification instructions](lean/README.md)

We give a fully polynomial randomized approximation scheme (FPRAS) for counting the no-broken-circuit (NBC) bases of a matroid given by an independence oracle. As a corollary, we obtain an FPRAS for counting the acyclic orientations of an undirected graph. For any $0 < \varepsilon \le 1$, both algorithms achieve relative error at most $\varepsilon$ with probability at least $3/4$.

Our algorithm uses the **weighted down-up walk on complete flags of flats** proposed by [Leake, Lindberg and Oveis Gharan (FOCS 2025)](https://arxiv.org/abs/2503.01005v3). For every loopless matroid of rank at least two on $m$ elements, we prove that this walk mixes in time polynomial in $m$ for any fixed total variation tolerance.

Each time we delete an element without lowering the rank, we use samples from the flag walk to estimate the ratio of the new NBC basis count to the previous count. [Guo and Mousa](https://arxiv.org/abs/2612.28979v1) estimate the same ratios using the **down-up walk on NBC bases**.

## Verify the Lean certificate

The archive `lean-certificate.zip` cited in Appendix A contains the same Lean sources and verification instructions as the `lean/` directory in this repository.

Install the [prerequisites](lean/README.md). If you downloaded the ZIP, extract it into an empty directory. From the repository root or the directory where you extracted the ZIP, run

```sh
cd lean
python3 verify.py
```

The first run downloads the pinned dependencies and needs several GB of disk space. The [verification script](lean/verify.py) recompiles the proofs and runs the [axiom audit](lean/Audit.lean). A successful run ends with

```text
VERIFIED | all modules compiled | audit passed
```

## What Lean verifies

| Paper | Result | Lean declarations |
| --- | --- | --- |
| Theorem 1.1 | Approximation guarantee for NBC bases | [`AO.Paper.nbc_correct`](lean/AO/PaperAlgorithm.lean#L160) |
| Corollary 1.2 | Approximation guarantee for acyclic orientations | [`AO.Paper.acyclic_orientations_correct`](lean/AO/PaperAlgorithm.lean#L168) |
| Theorem 1.3 | Lower bound on the spectral gap of the flag walk | [`AO.Discrete.flag_gap`](lean/AO/FlagGap.lean#L18) |
| Theorem 1.4 | Unbounded mixing times and vanishing spectral gaps for a family of simple matroids of rank four | [`AO.Lower.rank_four_lower`](lean/AO/Lower.lean#L16), [`AO.Lower.no_rank_bound`](lean/AO/Lower.lean#L40) |
| Proposition 6.1 | Reduction to the cycle matroid of the cone | [`AO.Cone.cone_count`](lean/AO/GraphCone.lean#L114) |

Appendix A describes the formalization. The running-time proofs appear in Sections 5.1 and 6 of the paper and are outside the scope of the Lean certificate.

## Original graph result

An earlier revision of this repository contains the [original paper on acyclic orientations](https://github.com/marceloarenassaavedra/AcyclicOrientations/blob/8aa0da5c3aad0c81526840042f639c52bf96f2c5/acyclic-orientations-fpras-paper.pdf) and its [Lean certificate and verification instructions](https://github.com/marceloarenassaavedra/AcyclicOrientations/tree/8aa0da5c3aad0c81526840042f639c52bf96f2c5/lean).
