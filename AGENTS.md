# Check a cycle scorer

Your caller wants to compare labels on a repeating sequence. A repeated closing position, hidden shift or different normalization can reverse the conclusion. Establish the scoring rule first, then return exact fractions with the assumptions that make them comparable.

## Choose the task

Use [one step](docs/step.md) for a single move clockwise. Use [uniform jumps](docs/jumps.md) only when the jump size is independently uniform over the whole cycle, including zero, and available to the predictor. The start is uniform in both tasks. A single position, including a last position equal in value to the first one, is a real observation. Closing the cycle adds an edge and no positions.

The [module](src/clock_labels.py) uses Python 3.12 and the standard library. There is no installed distribution. From a checkout add its `src` directory to the caller's import path. Use a working directory free of files named `clock_labels.py`.

- `score(word)` accepts a built-in string of 1 through 256 uppercase ASCII letters. No separators. It returns a frozen `Forecast` with length `n`, number of distinct labels `k`, fractions `one_step`, `log_factor` and `uniform`, and approximate log loss per position `nats`. The two square scores sum the component errors weighted by reciprocal destination frequency, then average over positions. Lower scores win. Comparing `log_factor` requires the same length.
- `cycle(n, k)` supplies one optimal one-step assignment. `minima(n, k)` gives a pair in the order `one_step, log_factor`. Supply built-in integers with `1 ≤ n ≤ 256` and `1 ≤ k ≤ min(n, 26)`.
- `threshold(k)` accepts any built-in integer at least five. This lower bound applies to uniform jumps when `k` does not divide `n`. The [proof](docs/jumps.md#evidence-boundary) includes a stronger finite-group result. It does not make the string API a general group solver.
- Bad inputs raise `ValueError`. The CLI uses status 2. An unsupported experimental protocol may still give syntactically valid input. Refuse it explicitly.

## Try a separate caller

From the checkout root with a POSIX shell, run this outside the project. It creates and removes one empty temporary directory.

```sh
repo=$PWD
caller=$(mktemp -d) || exit 1
(
  cd "$caller" || exit 1
  PYTHONPATH="$repo/src" python3 -BS - <<'PY'
from clock_labels import score, threshold
for w in ("ABCDEFGA", "ABCDAEFG"):
    x = score(w)
    print(w, x.one_step, x.log_factor, x.uniform, threshold(x.k))
try:
    score("A B")
except ValueError as e:
    print(e)
PY
)
rmdir "$caller"
```

Expect `ABCDEFGA 3/4 4 13/16 3/4` and `ABCDAEFG 1 4 3/4 3/4`, then a refusal for the space. The two As move from adjacent positions to opposite ones. Only A has an uncertain successor. For an independent check of the last score, tabulate all eight jumps. Staying put and moving four places give deterministic predictions. Each of the other six separates both As into different singletons and gives normalized square loss one. The average is 6/8.

## Trace and verify

`score` counts the final edge back to the first letter. For each ordered edge between classes it subtracts the squared count divided by the two class sizes from `k` to obtain `one_step`. The log factor is a ratio of integer products. For `uniform` it counts within-class pairs by offset. [The tests](tests/test_clock.py) check the same values by evaluating the actual conditional forecasts at each position for each jump.

From the root these commands require no downloads or writes and should take a few seconds. Expect seven tests to pass, the tie count 45 of 64 and a silent CSV comparison.

```sh
PYTHONPATH=src python3 -BS -m unittest discover -s tests -v
python3 -BS experiments/check_tables.py
PYTHONPATH=src python3 -BS experiments/check_jumps.py | cmp - evidence/jumps.csv
```

For interface changes rerun the caller and the [README commands](README.md#quick-start). For mathematical changes repeat the [integer searches and independent counts](docs/evidence.md) and the [Lean replay](formal/README.md). The guides describe their toolchains, temporary build files and downloads. The compiled proofs check mathematical ingredients only. Changing how jumps are sampled requires a new derivation.

See [citation](CITATION.cff), [software license](LICENSE) and [notices](NOTICE) before reuse.
