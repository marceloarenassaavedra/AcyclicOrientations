# An FPRAS for counting acyclic orientations

Lean 4 certificate for the discrete proof by Marcelo Arenas and María Alejandra Schild, 15 December 2026.

**Theorem 1.1** is [`AO.Paper.acyclic_orientations_fpras`](AO/PaperAlgorithm.lean). It gives a randomized approximation scheme for the number of acyclic orientations of any finite graph with enumerated vertices and edges. The proof supplies the mixing bound, implements the estimator with dyadic transition probabilities and fair bits, and proves a relative error guarantee with success probability at least 3/4. The cost bound uses the indexed table and integer operation model in Section 5 of the paper.

Appendix A of the accompanying paper describes this certificate. See Section A.2 for the proof map and Section A.3 for the verification command.

## Supporting documents

* [Proof notes](PROOF.md) give the mathematical argument for the discrete spectral gap and the counting algorithm.
* [Cost model](COST.md) specifies the operations, word lengths and scope of the running time guarantee.
* [Certificate guide](CERTIFICATE.md) identifies the accompanying LaTeX and PDF files by their SHA-256 digests and maps statements to Lean declarations.

## Run the check

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or newer and the usual command-line tools including `curl` and `tar`. Elan puts `lean` and `lake` on PATH. The first run needs internet access and several GB of free space. There are no Python package dependencies.

Unzip the archive, open a terminal in the extracted `lean` directory and run

```sh
python3 verify.py
```

On Windows, use `py -3 verify.py` if that is the name of your Python launcher. The checker runs on the command line and needs no editor. Keep this directory outside a cloud-sync folder when possible, since Lake creates a large local `.lake` cache. For low-memory machines use `python3 verify.py --jobs 1`.

A successful run exits with status zero and ends with

```text
VERIFIED | all modules compiled | audit passed | demo passed
```

Read the preceding `AUDIT OK` line for the number of modules, theorem declarations and axioms. The included [reference run](verified.log) is for comparison. The order of finished modules may vary. A log alone is insufficient for independent verification.

## What runs

1. Elan selects Lean from [lean-toolchain](lean-toolchain). Lake resolves [the locked packages](lake-manifest.json). Mathlib is pinned to `bd681bc33a22201938feb3796dfad236496726dd`. The checker uses the Lean interpreter to run the Mathlib cache client, which avoids a native linker problem on some Macs. Do not run `lake update` for this certificate.
2. [verify.py](verify.py) checks the Lean version and Git revisions, computes a digest of the named proof sources and verifies import coverage. It builds all AO modules in a new temporary directory with warnings as errors. Only that directory and the locked package libraries enter the project search path. No AO binaries are distributed.
3. [Audit.lean](Audit.lean) prints theorem types and checks all imported AO theorems, including private ones. Unexpected axioms fail the run. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. In particular, `sorryAx` is rejected. Logical hypotheses are part of each theorem's type, so an axiom check does not make a conditional theorem unconditional.
4. [Demo.lean](Demo.lean) evaluates small cases, checks assertions and compares its output with [demo.log](demo.log). The full worst-case sample budget is very large even on small graphs. The proof covers every random tape without enumerating the tapes at runtime.

With previously fetched dependencies, the same check runs offline. To share a package cache between checkouts use `python3 verify.py --packages /path/to/.lake/packages` with the exact pinned revisions already built.

## Inspect the proof with Lake

The following commands provide a second way to build and inspect the project without Python. Run them in order. The first two prepare Mathlib and can be skipped if the cache is ready.

```sh
lake build +Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
lake build AO
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Demo.lean
```

Once `lake build AO` succeeds, the following Lean commands display the main theorem and its axiom dependencies.

```lean
import AO

#check AO.Paper.acyclic_orientations_fpras
#print axioms AO.Paper.acyclic_orientations_fpras
```
