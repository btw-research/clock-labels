# What Lean checks

[One step](../docs/step.md) and [announced jumps](../docs/jumps.md) use different hypotheses. The Lean files use unscaled conditional predictions and put the label-size weights in the loss.

- [StrideWords.both](Arithmetica/StrideWords.lean) assumes one transitive permutation, a surjective labeling and a nonzero remainder. It proves the normalized square lower bound for any predictor and the bound on total conditional entropy. Divide the latter by the number of positions for nats per step. [StrideRatio](Arithmetica/StrideRatio.lean) compares log predictors with positive probabilities on observed edges. [StrideWitness](Arithmetica/StrideWitness.lean) checks arithmetic under assumptions about a single split row. Construction, equality cases and the partition counts also use written arguments.
- [ShiftError](Arithmetica/ShiftError.lean) covers the optimum given a group action. [ShiftLaw](Arithmetica/ShiftLaw.lean) relates the average loss to the same-cell overlap. [CellOverlap](Arithmetica/CellOverlap.lean) and [SeventhGap](Arithmetica/SeventhGap.lean) supply the overlap conditions and a subgroup rounding lemma. [IndexGap](Arithmetica/IndexGap.lean) checks nine scalar steps in the threshold argument. The parity refinement by averaging on cosets, assembly of the theorem and the sharp examples still require the written proof. The subgroup result in ShiftLaw alone uses a different threshold.
- There is no formal verification of Python or C++.

Install Elan and Git. From this directory, allow network access and several gigabytes for Lean 4.19.0, Mathlib and dependencies. Omit the first command to build Mathlib from source.

```sh
lake exe cache get
lake build
lake env lean -j1 --run Replay.lean roots.txt
```

[Replay.lean](Replay.lean) checks the transitive axioms of [90 listed theorems](roots.txt), allowing `propext`, `Classical.choice` and `Quot.sound`. It replays local declarations with the library imports as a base and compares the types and values. Expect a final `replayed` line giving 90 theorems and 147 declarations.
