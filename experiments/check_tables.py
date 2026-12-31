"""Check both ring enumerations, all observed tie classes and large examples."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod, log
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
E = ROOT / "evidence"


@cache
def partitions(n, k):
    if k < 1 or k > n:
        return 0
    if k == 1 or k == n:
        return 1
    return k * partitions(n - 1, k) + partitions(n - 1, k - 1)


def rotated(w):
    return w[1:] + w[:1]


def scores(w):
    m = Counter(w)
    c = Counter(zip(w, rotated(w), strict=True))
    # Compare exact rational products, with zero-weight events omitted.
    ratio = F(prod(n**n for n in m.values()), prod(n**n for n in c.values()))
    square = sum((F(h * (m[i] - h), m[i] * m[j]) for (i, j), h in c.items()), F(0))
    return square, ratio


def optimum(n, k):
    q, r = divmod(n, k)
    if not r:
        return F(0), F(1), Counter({F(0): 1})
    square = 1 - F(q, q + 1) ** 2
    ratio = F((q + 1) ** (q + 1), q**q)
    d = k - r
    keys = Counter()
    for c in range(d // q + 1):
        b = d - q * c
        v = F(1) if b * c else 1 - F(q if b else 1, q + 1) ** 2
        keys[v] += F(n, 1 if q > 1 else 2)
        a = k - b - c
        z = tuple(range(a))
        assert a >= 1
        word = (z + tuple(range(a, a + b))) * q + z + tuple(range(a + b, k))
        assert len(word) == n and len(set(word)) == k and scores(word) == (v, ratio)
    assert min(keys) == square and keys[square] == n
    assert all(x.denominator == 1 for x in keys.values())
    return square, ratio, keys


def scan(maximum):
    # Independent generation: assign a subset to the block of the smallest
    # unassigned position, then partition the complement, fixing names by order.
    for n in range(1, maximum + 1):
        word = [-1] * n

        def visit(rows, k):
            if not rows:
                yield tuple(word)
                return
            first, *rest = rows
            word[first] = k
            for selected in product((False, True), repeat=len(rest)):
                free = []
                for use, j in zip(selected, rest, strict=True):
                    if use:
                        word[j] = k
                    else:
                        free.append(j)
                yield from visit(free, k + 1)

        yield from visit(list(range(n)), 0)


def independent(maximum=9):
    data = {}
    for w in scan(maximum):
        key = (len(w), 1 + max(w))
        x, y = scores(w)
        tab = data.setdefault(
            key, dict(square=Counter(), positive=Counter(), equal=Counter(), log={})
        )
        tab["square"][x] += 1
        if x:
            tab["positive"][x] += 1
            if min(Counter(w).values()) == max(Counter(w).values()):
                tab["equal"][x] += 1
        tab["log"].setdefault(y, Counter())[x] += 1
    return data


def top(c):
    return (min(c), c[min(c)]) if c else None


def check_example(row, n, k):
    if row is None:
        return None
    a, b, wins, w = row
    assert len(w) == n and len(set(w)) == k
    assert scores(w)[0] == F(a, b) and wins > 0
    return F(a, b), wins


def read(stem):
    items = [json.loads(line) for line in (E / (stem + ".jsonl")).read_text().splitlines()]
    assert [(x["n"], x["k"]) for x in items] == [
        (n, k) for n in range(1, 15) for k in range(1, n + 1)
    ]
    return items


def witness(q):
    n = (q + 1) ** 2
    k = q + 2
    first = tuple(i % k for i in range(n))
    trunk = tuple(range(q))
    second = (trunk + (q,)) * q + trunk + (q + 1,)
    assert len(second) == n and len(set(second)) == k
    f, g = scores(first)
    x, y = scores(second)
    assert g == y == F((q + 1) ** (q + 1), q**q)
    assert f == 1 - F(q, q + 1) ** 2 and x == 1
    return dict(
        q=q,
        n=n,
        k=k,
        optimal_square=str(f),
        other_square=str(x),
        ratio=str(x / f),
        factor=float(x / f),
        exp_total_numerator=g.numerator,
        exp_total_denominator=g.denominator,
        nats=log(g) / n,
    )


def study():
    small = independent()
    cells = []
    cases = 0
    tied = 0
    for a, b in zip(read("stride"), read("stride-entropy"), strict=True):
        n, k = a["n"], a["k"]
        q, r = divmod(n, k)
        assert a["codes"] == b["codes"] == partitions(n, k)
        assert all(b[j] == a[j] for j in ("n", "k"))
        best, pos, bal = [
            check_example(a[key], n, k) for key in ("best", "positive", "balanced")
        ]
        gold, price, ties = optimum(n, k)
        assert best == (gold, n if r else 1)
        assert scores(tuple(i % k for i in range(n))) == (gold, price)
        assert F(*b["opt"]) == price
        assert b["risks"] == [
            [v.numerator, v.denominator, int(x)] for v, x in sorted(ties.items())
        ]
        assert (pos is None) == (k == 1 or k == n)
        if r:
            cases += 1
            assert pos == best
            assert sum(ties.values()) == (
                n * (1 + (k - r) // q) if q > 1 else F(n * (k - r + 1), 2)
            )
            tied += int(len(ties) > 1)
        if k >= 2 and not r and q >= 2:
            assert bal[0] == F(4 * (q - 1), q * q)
            assert len(set(Counter(a["balanced"][3]).values())) == 1
        else:
            assert bal is None
        if (n, k) in small:
            t = small[n, k]
            assert sum(t["square"].values()) == partitions(n, k)
            assert (best, pos, bal) == tuple(
                top(t[j]) for j in ("square", "positive", "equal")
            )
            assert min(t["log"]) == price and t["log"][price] == ties
        cells.append(
            dict(
                n=n,
                k=k,
                codes=a["codes"],
                risk=str(gold),
                multiplicity=best[1],
                entropy_total_exp=str(price),
                entropy_wins=int(sum(ties.values())),
                risks={str(x): int(v) for x, v in sorted(ties.items())},
            )
        )
    print("Partitions", sum(r["codes"] for r in cells))
    print("Independent partitions", sum(sum(d["square"].values()) for d in small.values()))
    print("Log winners", sum(r["entropy_wins"] for r in cells))
    print("Split ties", tied, "of", cases)
    for q in (2, 99, 199):
        w = witness(q)
        print("q", q, "ratio", w["ratio"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    study()
