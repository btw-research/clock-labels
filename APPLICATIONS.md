# Pick the question your evaluator asks

Use a fully known periodic sequence and start at a uniformly random position. The predictor sees only the current label and the announced jump. In every comparison keep the position count, number of labels and scoring convention fixed.

## Choose a cycle

You can assign any of `k` labels to `n` indexed positions, with all labels used. For one step, [`cycle(n, k)`](src/clock_labels.py) attains the two minima returned by `minima(n, k)`. For seven positions and three labels the word `ABCABCA` reaches 5/9 and 27/4. [The lower bounds](docs/step.md#how-to-derive-the-two-minima) rule out an improvement under these assumptions. If you must preserve a fixed count for each label, check those counts separately.

## Break a log loss tie

You have two words of the same length and label count. Use [`score(word)`](src/clock_labels.py) and compare `log_factor` exactly. If tied, inspect `one_step` before picking a model for normalized square loss. `ABCDEA` and `ABCADE` both score 4 on the factor, but the former cuts the square cost from 1 to 3/4. [The exhaustive searches](docs/evidence.md#one-step) show this can happen at many sizes. Use a different comparison for unweighted squared error or for models that keep a history.

## Check a random jump score

An evaluator picks a position and an independent jump uniformly from 0 through `n−1`. It tells the predictor which jump was drawn. Use [`score(word).uniform`](src/clock_labels.py) to get the exact minimum normalized square loss for the word. At five or more labels, if the label count does not divide the length, a claim below `threshold(k)` contradicts [the general bound](docs/jumps.md). Equality is possible, as the [six-position check](evidence/jumps.csv) shows. A higher score need not be attainable. Decline the comparison for unannounced jumps or a fixed stride.
