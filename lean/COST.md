# Cost of the algorithm with explicit vertex and edge orders

## Result

The theorem [`AO.Runtime.run_bound`](AO/RuntimeStage.lean) proves that the metered evaluation returns the same result as [`AO.Ordered.output`](AO/Ordered.lean) for **every bit tape**. Suppose the input has $P$ edges and $r$ vertices, and simplification leaves $p\le P$ edges. The integer parameter $a\ge 1$ specifies a relative error tolerance of $1/a$. The cost of the metered evaluation is at most `AO.Runtime.poly P r a`. The theorem [`poly_degree`](AO/RuntimeCost.lean) proves that there is a fixed natural number $d$ such that

$$
\operatorname{poly}(P,r,a)\le (P+r+a+2)^d
$$

for all parameter values. This worst-case bound holds uniformly over all bit tapes. The accuracy proof additionally uses the uniform distribution on tapes.

## Cost model

The model uses indexed tables. The input specifies the order of the vertices and the order of the edges. Vertex indices represent endpoints, incidence vectors represent edge sets, and a table with one incidence vector per level represents a flag. A Boolean matrix records connectivity. The algorithm reads the bit tape in blocks. For each walk it can process the blocks from last to first, as in [`walk`](AO/RuntimeDraw.lean), without copying portions of the tape.

[`RuntimeCost.lean`](AO/RuntimeCost.lean) defines the charges in this model. An instruction on words of at most $w$ bits costs $32(w+1)^2$ units. This uniform charge is conservative for indexed access, reading a bit, Boolean tests, comparisons, addition, and schoolbook multiplication and division of unsigned integers. The charge is **part of the definition of the model**. A gate-level implementation and verification of each instruction and a formal simulation of this RAM by a Turing machine are outside the scope of the project.

The metered evaluation tracks costs at two levels. In [`RuntimeMeter.lean`](AO/RuntimeMeter.lean), `Meter.ops` counts word instructions. In [`RuntimeStage.lean`](AO/RuntimeStage.lean), `stage` multiplies its instruction count by the charge for the word width of that stage. The function `run` adds the stage costs and the cost of work outside the stages. Several internal routines have fixed charges determined by their dimensions. The counts for nested sums and products, the two endpoints of each interval, walk steps and independent runs combine the counts of their constituent operations.

| Routine | What the model counts |
| --- | --- |
| Preprocessing and output | `totalCost` allocates a quadratic instruction budget for detecting loops, removing duplicate endpoint pairs, assigning indices and combining the integer factors. Each stage has an additional linear allowance for its cone. |
| Closure | `closeOps` covers initialization by testing edges against vertex pairs, the pivot updates and the final edge filtering. [`Floyd.computeWith_spec`](AO/Reachability.lean) verifies the resulting closure and the number of matrix entries processed across all pivots. For an enumeration of $v$ vertices without repetitions, this count is exactly $v^3$. |
| Support of a transition row | For a cone with $m$ edges, [`RuntimeScan.lean`](AO/RuntimeScan.lean) considers $(r-1)m^2$ combinations of a site and an ordered pair of edges. Each trial uses two closures. [`raw_bound`](AO/RuntimeMeter.lean) bounds the list length before deduplication, and [`support_length`](AO/RuntimeScan.lean) bounds the number of distinct states by $(r-1)m$. The charge for deduplication covers comparing all pairs of successful results. |
| Row arithmetic | `ticketOps` covers comparing observations, computing the layer sizes and their suffix sums, forming products, computing a factorial and taking an integer quotient. [`step_eval`](AO/RuntimeMeter.lean) allows for recomputing denominators and sums at both endpoints of every interval while sharing the list of states. [`step_eq`](AO/RuntimeStep.lean) proves that the selected state agrees with the draw from the rounded distribution in that list order. |
| Independent runs | [`walk_eval`](AO/RuntimeMeter.lean) proves the cost bound for a walk by induction. [`replica_spec`](AO/RuntimeStage.lean) includes the integer correction for the first layer. [`stage_spec`](AO/RuntimeStage.lean) accounts for summing the observations over all runs and clipping the resulting estimate. The model charges for constructing the initial flag in each run. |

## Operand sizes

[`RuntimeWidth.lean`](AO/RuntimeWidth.lean) bounds the number of bits needed for the largest operands. The theorem `profile_width` bounds the products and the integer numerators obtained by using a common factorial denominator. The theorem `step_width` covers the site denominators, their product, the numerators, the prefix sums, the shift by a power of two and the integer divisions used to compute thresholds. The theorem `answer_width` includes the doubled sum used in clipping and both output integers. The theorem `workspace` checks that these widths and the loop bounds fit within the word width allocated to each stage. For products of positive integers and sums of natural numbers, the final values bound all partial products and sums, respectively.

## Scope

The formal cost guarantee applies to the charges and representations described above. Formulas in the dimensions of the inputs specify the costs of primitive routines such as initializing a matrix, filtering edges and computing products from layer sizes. A formal analysis at a lower instruction level would also need to justify these charges in that model.

The last paragraph of Section 5 of the paper explains how to simulate the table operations on a Turing machine. There are polynomially many entries of polynomial bit length, so even a full scan for each lookup incurs only polynomial overhead. This simulation is a mathematical argument outside the Lean formalization.

The proof does not measure the memory use, access patterns or lazy evaluation of code generated by a particular compiler, or the running time of the Python verifier. Compiled code may use different representations of the finite sets and functions in the mathematical specification. The cost counter describes the implementation with explicit tables.

## Rational input and executable program

The input length accounts for the full vertex list (including isolated vertices), the edge list and the binary encodings of both integers specifying the tolerance. For a requested tolerance $u/v$ with $0<u\le v$, [`Accuracy.lean`](AO/Accuracy.lean) computes $a=\lfloor(v+u-1)/u\rfloor$ by integer division. If $b$ is the bit length of $v$, each input integer occupies at most $b$ bits and the dividend occupies at most $b+1$ bits. The function [`evaluateMeter`](AO/Fpras.lean) charges for four word operations of width $b+1$ to read the pair, add, subtract and divide. Their total cost is $128(b+2)^2$.

The theorem [`AO.Exec.fpras`](AO/Fpras.lean) includes this conversion and relates the metered evaluation to the executable function [`AO.Exec.run`](AO/ExecRun.lean) through [`metered_spec`](AO/ExecCorrect.lean). For every ordering of both input lists and every tape, the two evaluations return the same pair of integers. If the graph has a loop or has no edges, the algorithm returns the exact value directly and incurs the preprocessing charge. In the general case, the metered evaluation uses the table representation. The equality of the outputs holds even when Lean's concrete representation gives a different cost to a list access or a membership test.
