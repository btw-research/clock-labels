"""Check left-action prediction against right-pair counts on five small groups."""

import csv
import sys
from collections import Counter
from fractions import Fraction as F
from math import lcm

from clock_labels import score, threshold


def labelings(n):
    # Fix names by order of first use. Stop if fewer than five labels are possible.
    def grow(w, k):
        if k+n-len(w) < 5:
            return
        if len(w) == n:
            yield w, k
            return
        for i in range(k+1):
            yield from grow(w+(i,), max(k, i+1))
    yield from grow((), 0)


def table(n, reflect=False):
    def mul(a, b):
        if not reflect:
            return (a+b) % n
        # (sign, rotation) sends t to rotation + (-1)^sign t on n/2 points.
        size = n//2
        f, x = divmod(a, size)
        g, y = divmod(b, size)
        return size*(f ^ g)+(x+(-1)**f*y) % size
    return tuple(tuple(mul(a, b) for b in range(n)) for a in range(n))


def verify(group, reflect):
    n = len(group)
    unit = lcm(*range(1, n+1))
    best = {}
    counts = Counter()
    for w, k in labelings(n):
        if not n % k:
            continue
        counts[k] += 1
        mass = Counter(w)
        scale = [unit//mass[i] for i in range(k)]
        retained = 0
        for row in group:
            c = Counter((w[x], w[row[x]]) for x in range(n))
            retained += sum(h*h*scale[i]*scale[j] for (i, j), h in c.items())
        paired = sum(sum(scale[w[x]] for x in range(n) if w[x] == w[group[x][t]])**2
                     for t in range(n))
        if paired != retained:
            raise ArithmeticError("left and right averages disagree")
        loss = k-F(retained, n*unit**2)
        if not reflect and score("".join(chr(i+65) for i in w)).uniform != loss:
            raise ArithmeticError("API disagrees with enumeration")
        if loss < threshold(k):
            raise ArithmeticError("violates nondivisibility bound")
        best[k] = min(best.get(k, loss), loss)
    if best[n-1] != threshold(n-1):
        raise ArithmeticError("unexpected gap at n-1")
    for k in sorted(best):
        yield k, counts[k], best[k], threshold(k)


def main():
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["family", "order", "labels", "partitions", "minimum", "threshold"])
    for name, sizes in [("cyclic", (6, 7, 8)), ("dihedral", (6, 8))]:
        reflect = name == "dihedral"
        for n in sizes:
            for row in verify(table(n, reflect), reflect):
                out.writerow([name, n, *row])


if __name__ == "__main__":
    main()
