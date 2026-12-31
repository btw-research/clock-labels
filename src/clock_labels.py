"""Exact prediction losses for short, fully observed cycles."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import log
from string import ascii_uppercase

MAX_SLOTS = 256


@dataclass(frozen=True)
class Forecast:
    """The optimal scores for one fixed labeling."""

    n: int
    k: int
    one_step: Fraction
    log_factor: Fraction
    uniform: Fraction

    @property
    def nats(self) -> float:
        """Approximate one-step natural log loss per position."""
        return (log(self.log_factor.numerator) - log(self.log_factor.denominator)) / self.n


def _check_counts(n, k):
    if type(n) is not int or not 1 <= n <= MAX_SLOTS:
        raise ValueError(f"n must be an integer from 1 to {MAX_SLOTS}")
    if type(k) is not int or not 1 <= k <= min(n, len(ascii_uppercase)):
        raise ValueError("k must be an integer from 1 to min(n, 26)")


def cycle(n: int, k: int) -> str:
    """An optimal one-step word for both losses, given n positions and k labels."""
    _check_counts(n, k)
    return "".join(ascii_uppercase[i % k] for i in range(n))


def minima(n: int, k: int) -> tuple[Fraction, Fraction]:
    """One-step normalized square minimum and exp(n times minimum log loss)."""
    _check_counts(n, k)
    q, r = divmod(n, k)
    if r == 0:
        return Fraction(0), Fraction(1)
    return 1 - Fraction(q, q+1)**2, Fraction((q+1)**(q+1), q**q)


def threshold(k: int) -> Fraction:
    """Uniform announced shifts. Strictly below this score implies k divides n."""
    if type(k) is not int or k < 5:
        raise ValueError("the threshold requires an integer k of at least 5")
    return Fraction(k-1, k+1) if k % 2 else Fraction(2*k-1, 2*(k+1))


def _retained(positions, n):
    # At each offset d, total the fractions of each class that stay
    # in that class. Count directed pairs within each class once.
    totals = [Fraction(0) for _ in range(n)]
    for indices in positions.values():
        hits = Counter((b-a) % n for a in indices for b in indices)
        for d, count in hits.items():
            totals[d] += Fraction(count, len(indices))
    return sum(x*x for x in totals) / n


def score(word: str) -> Forecast:
    """Use a uniform start and wrap the last position to the first.

    The predictor sees only the current label and the jump size.
    The uniform score averages all n announced jumps, including zero.
    """
    if type(word) is not str or not 1 <= len(word) <= MAX_SLOTS:
        raise ValueError(f"use a string of 1 to {MAX_SLOTS} uppercase ASCII letters")
    if any(c not in ascii_uppercase for c in word):
        raise ValueError("use only uppercase ASCII letters A to Z")
    n = len(word)
    sites = defaultdict(list)
    for i, a in enumerate(word):
        sites[a].append(i)
    k = len(sites)
    edges = Counter(zip(word, word[1:]+word[:1], strict=True))
    risk = Fraction(k)
    for (a, b), count in edges.items():
        risk -= Fraction(count**2, len(sites[a])*len(sites[b]))

    factor = Fraction(1)
    for indices in sites.values():
        factor *= len(indices)**len(indices)
    for count in edges.values():
        factor /= count**count

    return Forecast(n, k, risk, factor, k - _retained(sites, n))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("word", nargs="?", help="one turn around the clock, uppercase A to Z")
    args = parser.parse_args()
    try:
        for word in (("ABCDEA", "ABCADE") if args.word is None else (args.word,)):
            result = score(word)
            print(word, "one step", result.one_step, "log factor", result.log_factor,
                  "uniform jumps", result.uniform)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
