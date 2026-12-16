# Verifying Theorem 1.1

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or later, `curl` and `tar`.
The first run downloads Lean and Mathlib and needs several GB of disk space.

From this directory, run

```sh
python3 verify.py
```

The script rebuilds the proof in a temporary directory.
[Audit.lean](Audit.lean) prints the statement of
[`AO.Paper.acyclic_orientations_fpras`](AO/PaperAlgorithm.lean)
and checks that every theorem in the project uses only
`propext`, `Classical.choice` and `Quot.sound` as axioms.
A successful run ends with

```text
VERIFIED | all modules compiled | audit passed
```
