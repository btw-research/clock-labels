# Count the ties

Treat positions as indexed. Forget the names of the labels. Rotating the positions can change the partition. We counted every partition for each length 1 through 14 and every possible number of labels. These are exact calculations on a finite family, with no sampling uncertainty.

## One step

- [Square search](../experiments/stride.cpp) assigns labels in order of first use. It keeps integer transition counts and a common denominator, the square of the least common multiple of 1 through the length. [Each row](../evidence/stride.jsonl) gives length `n`, label count `k`, total partitions `codes` and the best result. Each result lists a numerator, denominator, number of winners and one example in lowercase. Convert to uppercase for `score`. The `positive` and `balanced` columns restrict to strictly positive risk, respectively over all sizes and equal sizes. Null means no example.
- [Log search](../experiments/stride_entropy.cpp) visits the partitions in the opposite assignment order. It compares the rational numbers `exp(n H)` using cross-products. [Its rows](../evidence/stride-entropy.jsonl) store the winning factor as `opt` and the histogram of normalized square loss among the log winners as `risks`. Each histogram entry gives numerator, denominator and count. The cross-products fit signed 128-bit integers since each factor numerator and denominator is at most 14¹⁴. The length cap is part of the arithmetic contract.
- [Independent check](../experiments/check_tables.py) constructs subsets containing the first unassigned position, recursively partitions the remaining positions and evaluates both objectives. This duplicates all 26,442 partitions through length nine by a different route. For all 105 pairs of sizes it checks the saved minima, number of partitions, witnesses and predicted multiplicities from [the written argument](step.md#which-optima-can-the-losses-distinguish). It also scores the longer examples directly from the strings of integer labels, outside the short-word API.

The two searches each scored **223,578,343** partitions. The 105 size pairs give 1,767 log winners altogether. In 64 pairs the label count does not divide the length. In **45 of those 64** at least one log winner has worse square loss than another. Counts refer to these size pairs, without weighting by the number of partitions in a pair.

Use Python 3.12 from the root to check the saved tables. Assertions must be enabled.

```sh
python3 -BS experiments/check_tables.py
```

To regenerate the raw tables from the root on Linux with GCC 13 and a POSIX shell, run the following. Allow about a minute on a recent CPU. Both `cmp` commands should be silent. This writes two executables and two result files under a new temporary directory, which you can discard after inspection.

```sh
out=$(mktemp -d) || exit 1
g++ -std=c++20 -O3 experiments/stride.cpp -o "$out/square"
g++ -std=c++20 -O3 experiments/stride_entropy.cpp -o "$out/log"
"$out/square" > "$out/square.jsonl"
"$out/log" > "$out/log.jsonl"
cmp "$out/square.jsonl" evidence/stride.jsonl
cmp "$out/log.jsonl" evidence/stride-entropy.jsonl
```

## Uniform announced jumps

[check_jumps.py](../experiments/check_jumps.py) compares the full left-action transition tables with the right-pair calculation for every partition into at least five classes whose count does not divide the group order. It uses the cyclic groups of orders 6, 7 and 8 plus the symmetries of a triangle and a square, of orders 6 and 8. The latter two test multiplication order where swapping the operands can change the answer. Cyclic results must also match the public API.

```sh
PYTHONPATH=src python3 -BS experiments/check_jumps.py | cmp - evidence/jumps.csv
```

[Each row](../evidence/jumps.csv) records the group family and order, number of labels, number of tested partitions and actual minimum beside the general threshold. At seven positions with five labels the best cyclic score is **8/7**, well above 2/3. Equality is guaranteed across the family of possible groups by an example of order six. It need not hold at a specified length.
