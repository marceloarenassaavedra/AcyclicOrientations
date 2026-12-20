# Verifying the Lean certificate

Install [Elan](https://github.com/leanprover/elan), Git, Python 3.9 or later,
`curl` and `tar`. Make sure `lean` and `lake` are on your `PATH`.
The first run needs an internet connection and several GB of disk space
to download the pinned versions of Lean, Mathlib and their dependencies.

From this directory, run

```sh
python3 verify.py
```

The [verification script](verify.py) checks the dependency revisions,
compiles the proofs in a temporary directory and runs
[Audit.lean](Audit.lean). The audit prints the main
statements and checks that every theorem uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. The last line should be

```text
VERIFIED | all modules compiled | audit passed
```

[PaperAlgorithm.lean](AO/PaperAlgorithm.lean) defines the estimator and
states its guarantees. Both `AO.Paper.nbc_correct` and
`AO.Paper.acyclic_orientations_correct` prove that the output has a
positive denominator on every tape and meets the requested relative
error with probability at least 3/4. The paper gives the running-time
analysis separately.

[FlagGap.lean](AO/FlagGap.lean) proves the spectral gap bound.
[Lower.lean](AO/Lower.lean) gives the rank-four examples and rules out
a mixing-time bound depending only on rank.
