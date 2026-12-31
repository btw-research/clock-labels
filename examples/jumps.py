"""Compare one-step minimum scores with announced random shifts."""

from clock_labels import cycle, minima, score, threshold

for k in (5, 6, 7, 8):
    n = k+1
    word = cycle(n, k)
    half = n//2
    opposite = word[:half]+word[-1]+word[half:-1]
    one, log_factor = minima(n, k)
    print(n, "slots with", k, "labels. One-step minima", one, log_factor)
    for w in (word, opposite):
        x = score(w)
        print(w, x.one_step, x.log_factor, x.uniform, "threshold", threshold(k))
