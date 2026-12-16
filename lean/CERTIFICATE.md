# Guide to the Lean certificate

**An FPRAS for counting acyclic orientations** by Marcelo Arenas and María Alejandra Schild. This guide refers to the 19-page paper dated 15 December 2026. The SHA-256 digests below identify the accompanying files.

| File | SHA-256 |
| --- | --- |
| `acyclic-orientations-fpras-paper.tex` | `0cbdbc7071b076e40f389a4f826fc557f745b481bc40e428130efc83d0f453d1` |
| `acyclic-orientations-fpras-paper.pdf` | `79cf9658ef3e96866b0e39aedcca9aafcd39eaabdf9fbac1a7c9fd5f162e32fc` |

The statement of Theorem 1.1 is [`AO.Paper.acyclic_orientations_fpras`](AO/PaperAlgorithm.lean). For the full type, search for that name in [verified.log](verified.log) or run the [checker](README.md). All module names below are relative to `AO`.

Appendix A of the paper describes this archive. Section A.1 states the scope of the verification, Section A.2 identifies the main Lean declarations, and Section A.3 gives the command for an independent check.

## Reading the statement

* The input consists of two finite types, an equality test on vertices, an enumeration of each type and the two endpoint functions of a graph. A graph can be disconnected, and may have loops, parallel edges and isolated vertices. The enumerations cover all labels and have the corresponding cardinalities. There is no promise about the order.
* Each orientation is a Boolean function on edge labels. [`Orientation.Acyclic`](AO/Orientation.lean) says that no vertex is related to itself by the nonempty transitive closure of the arc relation. The target in the theorem sums this predicate's indicator once per orientation. Rankings witness acyclicity and carry no multiplicity.
* Positive natural numbers $u\le v$ specify $\varepsilon=u/v$. [`Accuracy.ceiling`](AO/Accuracy.lean) uses integer division to obtain $a=\lceil v/u\rceil\le1+1/\varepsilon$.
* [`Exec.run`](AO/ExecRun.lean) returns two natural numbers, with a positive denominator on every tape. The probability in the statement is the fraction of the $2^{\mathrm{coinCount}}$ Boolean tapes giving an answer in $[(1-\varepsilon)A,(1+\varepsilon)A]$. That fraction is at least $3/4$.
* The same natural exponent $d$ works for every input. With $P$ input edges, $r$ vertices and $B=(P+r+a+2)^d$, the tape length and both output bit lengths are at most $B$. For every tape the metered evaluation reproduces the executable's pair, and its charge is at most $B+128(\mathrm{bitlength}(v)+2)^2$. The cost model uses indexed tables and explicit charges for integer operations and routines of specified dimensions. [Cost model](COST.md) explains the charges and the scope of the bound. The final paragraph of Section 5 explains why simulating these tables on a Turing machine costs only polynomial overhead. The formal proof covers the table model. The simulation and compiler performance are outside the theorem.

## Correspondence with the paper

| Paper | Declarations and sources |
| --- | --- |
| Sections 1.4 and 2.1. Orientations and preprocessing | [`ranked_iff_acyclic` and `count_eq_acyclic`](AO/Orientation.lean), [`input_count` and `input_simple`](AO/RuntimePrep.lean) |
| Lemmas 2.1 and 2.2. Rooted orientations and the cone | [`root_independent` and `average_cut`](AO/Average.lean), [`cone_identity`](AO/Rooted.lean), [contracted cone](AO/ContractCone.lean) |
| Lemma 2.3 and Proposition 2.4. Normalization | [`shuffle_weight`](AO/Profiles.lean), [enumeration](AO/LayerEnum.lean), [bijection](AO/FlagBridge.lean), [`total_flags` and `totals`](AO/Result.lean) |
| Section 3.1 and the telescoping product in Section 3.3 | [`deletion_contraction`](AO/Orientation.lean), [`R_mem` and `R_prod`](AO/Delete.lean) |
| Lemma 3.1 and the deletion ratio (3.4) | [`value_bounds` and `value_mean`](AO/FlagRatio.lean), [`expected`](AO/Algorithm.lean) |
| Proposition 3.2. Relative error | [`product_accuracy`](AO/Estimation.lean), [`total_mse` and `confidence`](AO/Confidence.lean), [`via_ratios`](AO/Integration.lean) |
| Section 4. The auxiliary measure, boundary terms and rank-three calculation | [rates](AO/DirectTilt.lean), [comparison of laws](AO/DirectBalance.lean), [connectivity](AO/GraphicConnected.lean), [square identity](AO/DiscreteLink.lean), [nonnegativity](AO/DiscretePSD.lean), [adjacent levels](AO/DiscreteAdjacent.lean), [diagonal terms and boundary contributions](AO/DirectSum.lean) |
| Theorem 4.1. Inverse gap at most $16(r-1)m^3$ | [finite linear argument](AO/RuntimeGap.lean), [comparison](AO/DirectCompare.lean), [`Discrete.flag_gap`](AO/FlagGap.lean) |
| Proposition 5.1. Dyadic approximation using fair bits | [mixing](AO/ChainMix.lean), [row support](AO/RuntimeScan.lean), [integer thresholds](AO/RuntimeStep.lean), [`walk_law` and `precision`](AO/RuntimeDraw.lean), [`close_law`](AO/Ordered.lean) |
| Theorem 1.1. Output and cost | [exact estimator](AO/ChainEstimator.lean), [`Ordered.success`](AO/Ordered.lean), [meter](AO/RuntimeMeter.lean), [`run_bound`](AO/RuntimeStage.lean), [word widths](AO/RuntimeWidth.lean), [`poly_degree`](AO/RuntimeCost.lean), [`metered_spec`](AO/ExecCorrect.lean), [`Exec.fpras`](AO/Fpras.lean), [main statement](AO/PaperAlgorithm.lean) |

The indices in Lean start at zero. For the stage of an edge with index $i$, `B G i` is the graph **after** removing that edge. Inserting the edge again and forming the cone gives `Algorithm.H G i`. The profile of a flag lists the layer sizes in reverse order. Its suffix sums are the flat sizes in the paper. The law comparison in `Ordered.close_law` uses the full sum of absolute differences, twice the paper's total variation distance.

The hypotheses of intermediate lemmas are discharged along the proof. In particular, `Algorithm.totals` provides the two normalizations used by `Algorithm.expected`. The proof of `Ordered.close_law` applies `Discrete.flag_gap` to each cone. `Ordered.success` combines that conclusion with the finite product law of the independent samples. The main theorem requires neither an external sampler nor a conjectural analytic estimate.

## Independent check

Run `python3 verify.py` as described in the [README](README.md). [Audit.lean](Audit.lean) checks the declarations for the proof map, prints the main statement and its axioms, and inspects the dependencies of every theorem in the imported project modules. It rejects local axioms and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The reference build checked 1,168 theorem declarations in 81 modules. The verifier also compiles the separate audit file and runs [examples](Demo.lean).

The examples cover direct answers, one transition, one small batch of observations, parallel-edge simplification and a bit-budget calculation. Even on one edge at tolerance $1/2$ the conservative budget is 2,876,634,877,132,800 bits. The examples do not run that entire experiment. The universal proof of the success probability is independent of those tests.
