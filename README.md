# Clock Labels

Compare ways to label a repeating sequence in Python. Find the best one-step prediction scores and check what happens when the next jump can be any size.

## Which clock should you keep?

You have six positions and five labels. A predictor sees the current label and must guess the next one. Two layouts **tie for the best log loss**. Score squared error with extra weight on rare labels and one wins. Tell the predictor to skip ahead by a random number of steps and **the winner reverses**.

[Choose a layout, break a tie or check a claimed score.](APPLICATIONS.md)

## What's inside

- [Python scorer](src/clock_labels.py) for one turn around a clock and a [comparison](examples/jumps.py) with different numbers of labels.
- [Tests](tests/test_clock.py) that rebuild forecasts for each jump, [two exhaustive searches](docs/evidence.md) and [raw counts](evidence).
- [One-step proof](docs/step.md), [uniform-jump proof](docs/jumps.md) and [Lean checks](formal/README.md) of the one-step bounds and parts of the jump argument.

## What can follow A?

Read each row left to right, then start again at the first letter. Choose a starting position uniformly. The predictor has no memory of earlier letters.

| Layout | After the first A | After the second A | The two As are |
| --- | --- | --- | --- |
| `ABCDEA` | B | A | neighbors across the end |
| `ABCADE` | B | D | opposite each other |

Only A has two possible successors. On either clock the best prediction after A gives each successor probability 1/2. Every other letter predicts its successor perfectly. The product of the reciprocals of those six correct-letter probabilities is therefore 4 on each clock. We call this the **log factor**. Take its natural log and divide by six to get log loss per step. Comparing factors avoids rounding a tie.

For **normalized square loss**, give each destination letter's squared prediction error a weight equal to the reciprocal of its frequency. Missing a rare letter costs more. The first clock puts some of the uncertainty on the more common A. That's cheaper than splitting it between B and D.

## Quick start

Use a POSIX shell and Python 3.12 from the checkout root. The scorer needs only the standard library, with no installation or download.

```sh
python3 -BS src/clock_labels.py
```

```text
ABCDEA one step 3/4 log factor 4 uniform jumps 3/4
ABCADE one step 1 log factor 4 uniform jumps 2/3
```

Lower is better in all three columns. The first two measure one step. The last averages normalized square loss over all six jumps, including staying put. The predictor knows the jump size before answering. With opposite As the three-step jump always carries A to A. Placing the As together loses that advantage.

## Try another schedule

[Choose a one-step labeling](APPLICATIONS.md#choose-a-cycle) by repeating the alphabet from A through the last allowed letter. Stop as soon as the positions run out. With seven positions and three labels you get `ABCABCA`.

```sh
PYTHONPATH=src python3 -BS - <<'PY'
from clock_labels import cycle, minima, score
w = cycle(7, 3)
x = score(w)
print(w, x.one_step, x.log_factor)
print((x.one_step, x.log_factor) == minima(7, 3))
PY
```

Expect `ABCABCA 5/9 27/4` and `True`. A has three occurrences, two leading to B and one to A. You can also [compare ties](APPLICATIONS.md#break-a-log-loss-tie) or [check an announced-jump result](APPLICATIONS.md#check-a-random-jump-score).

## How often do ties hide a difference?

Two independent integer searches each scored **223,578,343** partitions through length 14. Of the 64 length and label-count pairs with a remainder, **45** had log winners with different square losses. This counts pairs of sizes, not a probability for a random labeling. [Raw tables and counting conventions](docs/evidence.md) include a second enumeration by subsets through length nine. All 26,442 smaller partitions are covered by both methods.

On the five small groups in [the jump comparison](evidence/jumps.csv), counting pairs of equal labels reproduced the average from all the separate transition tables. At six positions and five labels, the best possible uniform-jump score is 2/3. At seven positions with the same five labels the best is 8/7.

## Two different guarantees

**One step.** For `n` positions and `k` distinct labels, divide `n` by `k` to get quotient `q` and remainder `r`. The best normalized square loss and best log factor are

| Condition | Square loss | Log factor |
| --- | --- | --- |
| `r = 0` | 0 | 1 |
| `r > 0` | `1 − (q/(q+1))²` | `(q+1)^(q+1) / q^q` |

One repeated alphabet with a partial last turn attains both. [The proof](docs/step.md) bounds what can enter a smallest label class and what must leave a largest one.

**Uniform announced jumps.** For `k ≥ 5`, a score strictly below `threshold(k)` implies `k` divides `n`. The threshold is `(k−1)/(k+1)` for odd `k` and `(k−1/2)/(k+1)` for even `k`. The six-position example shows why equality is different. [The proof](docs/jumps.md) counts pairs inside label classes and works for any finite group. The scorer takes a cyclic word.

[Lean](formal/README.md) checks the one-step lower bounds for a nonzero remainder and parts of the second argument. The classification of ties, the averaging step on cosets and assembling the full threshold proof remain written mathematics.

## Limits

Use one complete cycle of 1 to 256 uppercase ASCII letters. Each distinct letter is one label. Include each position exactly once and close the loop implicitly. Repeating the first letter at the end adds a position. Comparing log factors requires equal lengths. For different lengths compare `nats`, a floating-point approximation, and check that the tasks themselves are comparable.

A predictor that knows the starting position or remembers the past has extra information. A hidden jump, missing ticks, nonuniform starts or a different loss change the question. The threshold is a necessary condition for nondivisible lengths. It gives no general optimum for a fixed length. None of these results measures a trained model on observed data.

## Reproduce and adapt

```sh
PYTHONPATH=src python3 -BS -m unittest discover -s tests
PYTHONPATH=src python3 -BS examples/jumps.py
python3 -BS experiments/check_tables.py
PYTHONPATH=src python3 -BS experiments/check_jumps.py | cmp - evidence/jumps.csv
```

Expect seven passing tests, the six-position reversal, `Split ties 45 of 64` and a silent comparison. [Caller guide](AGENTS.md) covers external use and refusals. [Search reproduction](docs/evidence.md) includes the C++ programs.

## Credits and licensing

Nick Oak, with assistance from OpenAI Codex in mathematics, formalization, code, testing and writing. Cite [this software](CITATION.cff) with the commit used. This work has not been peer reviewed. We make no priority claim. See [related work on prediction scores](docs/step.md#evidence-and-scope) and [earlier partition results](docs/jumps.md#evidence-boundary).

Original software, Lean proofs, tests, examples and snippets use [PolyForm Noncommercial 1.0.0](LICENSE). Original prose and computed tables use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) for distribution and third-party terms. For commercial software rights use a [public issue](https://github.com/btw-research/clock-labels/issues) and keep confidential details out.
