# One step forces a remainder

[Compare announced jumps](jumps.md) · [Formal scope](../formal/README.md) · [Counting checks](evidence.md)

Put $N$ positions on a circular track. Color them with $K$ labels, each used at least once. Draw a uniform starting position. The predictor sees its label and must predict the label **one step clockwise**, with no other memory. We may choose both the coloring and the predictor. Write $N=qK+r$, with $0\le r<K$.

**One coloring simultaneously optimizes two different prediction losses.** Walk through all $K$ labels $q$ times and then repeat the first $r$. For $r=0$ both minima are zero. Otherwise the exact minima are

$$
  R_* = 1-\left(\frac q{q+1}\right)^2,\qquad
  H_* = \frac{(q+1)\log(q+1)-q\log q}{N}.
$$

Here $H$ is next-label log loss in nats. $R$ is expected squared Euclidean error, summed over all coordinates, for a one-hot target divided by the square root of the next label's marginal probability. The scaling fixes the uncentered second moment to the identity. The target itself changes with the labeling. A decoder for the position is not supplied.

## Why the choice of loss matters

For $N=(q+1)^2$ and $K=q+2$, call the first $q$ labels the trunk $T$, in a fixed order, and call the remaining two $B,C$. Superscripts mean repeat the preceding string.

| Code around the ring | Optimal next-label log loss | Normalized square loss |
|---|---:|---:|
| $(TBC)^q$ followed by the first entry of $T$ | $H_*$ | $1-(q/(q+1))^2$ |
| $(TB)^q\,TC$ | $H_*$ | $1$ |

At $q=2$ the two strings can be read as **ABCDABCDA** and **ABCABCABD**. At $q=99$ the ratio of squared risks is $10000/199=50.251\ldots$. At $q=199$, 40,000 positions and 201 labels, it is $40000/399=100.2506\ldots$. In the second code a single rare destination is always difficult to predict. The squared target puts extra weight on it. Log loss charges for the uncertainty of the departure, which is the same in both cases.

The direction of this example matters. A best square code is also best for log loss here. Some best log codes have much worse square loss.

## How to derive the two minima

Let $m_i$ be the number of positions of color $i$ and $C_{ij}$ the number of edges $i\to j$. Both row and column totals are $m$. All labels communicate along the walk. Put

$$
 P_{ij}=C_{ij}/m_i,\qquad Q_{ji}=C_{ij}/m_j.
$$

These are the forward and backward conditional probabilities. With scores $z_{ij}$ in **unscaled** coordinates, the squared loss is

$$
 \sum_{i,j}\frac{C_{ij}(1-z_{ij})^2+(m_i-C_{ij})z_{ij}^2}{m_j}.
$$

Subtracting the value at $z=P$ gives $\sum_{ij}(m_i/m_j)(z_{ij}-P_{ij})^2$. The optimal risk is

$$
 R=K-\sum_{ij}P_{ij}Q_{ji}=\sum_{ij}P_{ij}(1-Q_{ji})
   =\sum_{ij}Q_{ji}(1-P_{ij}).
$$

The best categorical forecast is also $P$. This follows row by row from $\log t\le t-1$. Assigning zero probability to an observed edge makes the log loss infinite. With $F(t)=t\log t$, including $F(0)=0$,

$$
 NH=\sum_i\left(F(m_i)-\sum_j F(C_{ij})\right).
$$

### A bound that uses the entire transition matrix

For **every** destination $j$,

$$
  1-R \le \sum_i P_{ij}^2. \tag{1}
$$

To see why, choose a random function $f$ by drawing one successor independently for each label, with probabilities $P$. Let $D(f)=\sum_i(1-Q_{f(i),i})$. Its mean is $R$.

If $f$ has a collision, two rows have the same successor. The two corresponding reverse probabilities sum to at most one, so $D(f)\ge1$. Otherwise $f$ is a permutation and

$$
  1-D(f)\le\prod_i Q_{f(i),i}
          =\prod_i P_{i,f(i)}
          \le \sum_{i:f(i)=j}P_{ij}.
$$

The first inequality is the union bound. The cell sizes cancel because $f$ permutes them. The last sum contains the single factor for the row mapping to $j$, and every other factor in the product is at most one. The last inequality from $1-D(f)$ to the sum also holds in the collision case. Average it. A term $P_{ij}$ is selected with probability $P_{ij}$, proving (1). This proof works for every finite stationary flow with positive marginals.

### Enter a smallest cell

If $r>0$, the sizes cannot all agree. Take a transition from a larger cell $i$ to a smallest cell $j$, using connectivity. Write $s=m_j\le q$, $a=C_{ij}$. Since $1\le a\le s$, the other incoming counts sum to $s-a$, so

$$
 \sum_k P_{kj}^2 \le
 \frac{a^2}{(s+1)^2}+\frac{(s-a)^2}{s^2}
 \le \frac{s^2}{(s+1)^2} \le \frac{q^2}{(q+1)^2}.
$$

After multiplication by $s^2(s+1)^2$ the difference in the middle inequality is $(s-a)((2s^2+2s+1)(a-1)+s+1)$. Together with (1) this proves the square bound.

### Leave a largest cell

Take a transition from a largest cell of size $M$ to a smaller one. The corresponding row must split. If the count of that edge is $a$, the other entries total $b=M-a$ and $a,b\ge1$. Their $F$ values sum to at most $F(b)$, by monotonicity of $\log$. Convexity gives $F(a)+F(b)\le F(M-1)+F(1)$, with equality only if $a=1$ or $b=1$. The other row costs are nonnegative, so

$$
 NH\ge F(M)-F(M-1)\ge F(q+1)-F(q).
$$

The last inequality uses $M\ge q+1$ and increasing increments. This establishes the log bound.

### Attainment

The repeated cycle with a partial last traversal has one branching row, the last label of the prefix. From this row of size $q+1$, a count of $q$ goes to the first omitted label of size $q$, and one edge returns to the first label of size $q+1$. All other rows are deterministic. Substitution into either formula proves attainment. With no remainder the repeated cycle is exact. Conversely a zero-risk walk advances by a deterministic function, which must be a single cycle on the labels. Thus the partition is periodic and $K$ divides $N$.


## Which optima can the losses distinguish?

Count partitions of the **indexed** positions, forgetting label names. With no remainder there is one zero-cost partition. Suppose $r>0$.

### The square optimum is unique up to rotation and renaming

Equality in the smallest-cell argument forces $s=a=q$ and $m_i=q+1$. Only $i$ feeds $j$. Pick any map of positive probability with $f(i)=j$. Its right side before averaging in (1) is $q/(q+1)>0$. Equality after averaging forces equality on this map, which therefore cannot have a collision. The product must equal that one factor. Every other row is deterministic.

The permutation has just one extra arrow in the original graph, from $i$ to a label $v$ of its own permutation cycle. Indeed a single edge between distinct cycles cannot support a stationary flow. Connectivity then requires just one cycle. The counts jump from $q$ to $q+1$ at $v$, return to $q$ at $j$, and stay constant elsewhere. Following the forced paths gives the repeated cycle plus its prefix. There is a distinguished origin even for $q=1$, since exactly one of the split row's arrows goes to the larger size. This gives exactly $N$ partitions.

### Log loss allows two return paths

In the log bound, equality requires a single split row of size $q+1$, sending counts $q$ and $1$. Reversing all arrows preserves $NH$ since the row and column totals are the same. Hence there is also just one merge, with the same two incoming counts. All other in-degrees and out-degrees are one, where degrees count distinct neighbors.

From the merge to the split there is a common path of $a\ge1$ labels, possibly one label if merge and split coincide. From the split there are two paths back to the merge. They have $b,c$ internal labels, visited $q$ times and once respectively. A direct edge has no internal labels. No earlier meeting or branching is possible because it would give a second merge or split. No path can close into a separate cycle by connectivity. Counting labels and visits gives

$$
 K=a+b+c,\quad N=(q+1)a+qb+c,\qquad
 D=K-r=b+qc,\quad a=r+(q-1)c.
$$

Conversely, for each integer $0\le c\le\lfloor D/q\rfloor$, concatenate the common path and the $b$ path, $q$ times, then the common path and the $c$ path once. This realizes the stated costs. The cyclic order of excursions is forced up to rotation, since one of the two paths is taken just once.

| Internal lengths | Square risk on this log optimum |
|---|---:|
| $c=0$ | $1-q^2/(q+1)^2$ |
| $b=0$ | $1-1/(q+1)^2$ |
| $b,c>0$ | $1$ |

These values follow from $\sum_{ij}Q_{ji}(1-P_{ij})$, in which only the split row contributes. The case $b=c=0$ cannot occur here.

* For $q>1$ the once-used arrow leaving the split marks the origin. There are $N(1+\lfloor D/q\rfloor)$ log-optimal partitions. All are square-optimal just when $D<q$.
* For $q=1$ exchanging the two paths gives the same family of rotations. Distinct lengths give $N$ rotations per unordered pair. For equal lengths the two half-turns have the same partition, giving $N/2$ rotations. There are $N(D+1)/2$ log-optimal partitions. All are square-optimal just when $D=1$.

### A different question when the sizes are equal

For $N=qK$, $q,K\ge2$, **fix** all sizes at $q$. The smallest positive $R$ is $4(q-1)/q^2$. Each split row costs at least $1-((q-1)^2+1)/q^2$ by concentration of its integer counts. At least two rows must split, since deterministic rows fill whole columns. To attain the bound, start with $q$ copies of every edge of a single $K$-cycle and exchange the destinations of one edge from each of two distinct rows. This retains a full cycle and equal in- and out-degrees. An Euler tour realizes the counts. The restriction matters. At $(N,K)=(8,2)$ the balanced value is $3/4$, while **AAABABAB** gives $16/25$.

## Evidence and scope

[StrideWords.both](../formal/Arithmetica/StrideWords.lean) turns a transitive permutation and a surjective labeling into both lower bounds for a nonzero remainder. See [formal coverage](../formal/README.md). The construction, equality cases, multiplicities and equal-size positive minimum have written arguments here and [finite checks](evidence.md).

For indicator features the probability-normalized transition matrix has entries $C_{ij}/\sqrt{m_i m_j}$. Its squared Frobenius norm gives the uncentered VAMP-2 score including the constant mode. Subtract it from $K$ to get $R$. See [Wu and Noé](https://arxiv.org/abs/1707.04659) and [Mardt et al.](https://arxiv.org/pdf/1710.06012#page=3). A continuous representation need not satisfy this integer bound. $H$ is the conditional entropy of the next label given the current one. With unbounded history the entropy rate of any such periodic sequence is zero.
