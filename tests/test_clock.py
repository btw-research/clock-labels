"""Score the actual point forecasts and compare them with the pair count."""

import unittest
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log

from clock_labels import cycle, minima, score, threshold


def direct(word, jump):
    """Rebuild the empirical conditional probabilities for this jump alone."""
    n = len(word)
    shifted = word[jump:] + word[:jump]
    sizes = Counter(word)
    pairs = Counter(zip(word, shifted, strict=True))
    risk = F(0)
    factor = F(1)
    for i, actual in zip(word, shifted, strict=True):
        factor *= F(sizes[i], pairs[i, actual])
        for j, count in sizes.items():
            predicted = F(pairs[i, j], sizes[i])
            risk += (int(actual == j) - predicted)**2 / count
    return risk, factor


class CycleTests(unittest.TestCase):
    def test_six(self):
        a, b = score("ABCDEA"), score("ABCADE")
        self.assertEqual((a.n, a.k, b.n, b.k), (6, 5, 6, 5))
        self.assertEqual((a.one_step, b.one_step), (F(3, 4), 1))
        self.assertEqual((a.log_factor, b.log_factor), (4, 4))
        self.assertAlmostEqual(a.nats, log(4)/6)
        self.assertEqual((a.uniform, b.uniform), (F(3, 4), F(2, 3)))

    def test_exhaustive(self):
        # All words, including repetitions, renamed copies and rotated copies.
        for n in range(1, 7):
            for letters in product("ABC", repeat=n):
                word = "".join(letters)
                result = score(word)
                self.assertEqual(direct(word, 1), (result.one_step, result.log_factor))
                self.assertEqual(sum(direct(word, d)[0] for d in range(n))/n,
                                 result.uniform)

    def test_sharp_examples(self):
        for k in range(5, 27):
            word = cycle(k+1, k)
            t = threshold(k)
            for j in range(1, k+1):
                w = word[:j] + "A" + word[j:-1]
                y = score(w)
                self.assertGreaterEqual(y.uniform, t)
                self.assertEqual(y.uniform == t, k % 2 == 0 or 2*j == k+1)
                self.assertEqual(y.log_factor, 4)

    def test_invariance(self):
        word = "XYZYZYYZZY"
        for y in (word[2:]+word[:2], word[::-1], word.translate(str.maketrans("XYZ","QRP"))):
            self.assertEqual(score(y), score(word))

    def test_minima(self):
        for n in range(1, 18):
            for k in range(1, n+1):
                a = score(cycle(n, k))
                self.assertEqual(minima(n, k), (a.one_step, a.log_factor))
                self.assertEqual(a.one_step == 0, n % k == 0)

    def test_ends(self):
        self.assertEqual(score("A").nats, 0.0)
        self.assertEqual(score("ABCABC").uniform, 0)
        self.assertEqual(score("X"*256).uniform, 0)
        self.assertEqual(score("XYZ").one_step, 0)
        self.assertEqual(threshold(64), F(127, 130))
        self.assertEqual(score(cycle(256, 26)).log_factor, minima(256, 26)[1])

    def test_invalid(self):
        for w in ("", "AA ", "ABC\n", "3", "A"*257, "a", "É", ["A"], 3, None):
            with self.assertRaises(ValueError):
                score(w)
        for n, k in ((False, 1), (2, True), (0, 1), (4, 0), (5, 6),
                     (50, 27), (257, 2), (2.0, 2), (5, "2")):
            for f in (minima, cycle):
                with self.assertRaises(ValueError):
                    f(n, k)
        for k in (True, 4, 5.0, F(6)):
            with self.assertRaises(ValueError):
                threshold(k)


if __name__ == "__main__":
    unittest.main()
