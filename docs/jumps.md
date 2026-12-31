# The best possible score without the right subgroup

[Compare one step](step.md) · [Formal scope](../formal/README.md) · [Reproduction](evidence.md)

## A threshold depending on the number of labels

Take a finite group $G$ with $N$ elements and any labeling onto $K$ nonempty classes. Draw independent uniform $x,a$ from $G$. Given only the current label and $a$, predict the label at $ax$ as a one-hot vector scaled by the reciprocal square root of that destination label's probability. Use mean **summed** squared error. Denote its minimum over predictors by $L$. For $K\ge5$, define

$$
T_K =
\begin{cases}
(K-1)/(K+1) & K \text{ odd},\\
(K-1/2)/(K+1) & K \text{ even}.
\end{cases}
$$

**Claim.** Among groups with no subgroup of index $K$ and all their labelings, the smallest possible $L$ is exactly $T_K$. Equivalently any predictor scoring strictly below that threshold forces an index-$K$ subgroup, in particular $K\mid N$. The examples attaining equality already have $N=K+1$, so the same constant is sharp for the divisibility implication alone.

| K | 5 | 6 | 7 | 8 | 12 | 64 |
|---|---:|---:|---:|---:|---:|---:|
| Threshold | 2/3 | 11/14 | 3/4 | 5/6 | 23/26 | 127/130 |

This is a worst-case bound across groups. A particular group can have a higher minimum. The Python scorer is for clocks, where the group operation is addition modulo $N$. We make no claim here for four labels.

## 1. A merged pair attains the bound

On the cycle of length $K+1$, merge just two positions into one label. If $K$ is odd, put them opposite one another. If $K$ is even, take neighbors. Put $S_i$ for the label classes, and

$$
p(t)=\frac1K\sum_i \frac{|\{x\in S_i:xt\in S_i\}|}{|S_i|},
\quad M=N/K,\quad E=\sum_t p(t)(1-p(t)).
$$

### Why the average counts pairs

For a jump $a$ let $C_{ij}(a)$ count the positions $x$ with $x\in S_i$ and $ax\in S_j$. Write $m_i=|S_i|$. Knowing the jump lets the predictor minimize separately for each $a$. By [completing the square](step.md#how-to-derive-the-two-minima), the best loss for this jump is $K-\sum_{ij}C_{ij}(a)^2/(m_i m_j)$.

Expand the square into ordered pairs $x,y$ in $S_i$. Write $y=xt$ and $u=ax$. Then $ay=ut$. For each $x,u$ there is exactly one choice $a=ux^{-1}$. Summing over $a$ before dividing by $N$, the weighted pair count is

$$
 \sum_t\left(\sum_i\frac{|\{x\in S_i:xt\in S_i\}|}{m_i}\right)^2
   = K^2\sum_t p(t)^2 .
$$

This explains the left action in the predictor and right multiplication inside $p$. Each same-label ordered pair contributes to exactly one $t$, giving $\sum_t p(t)=N/K$. Thus $L=K-K^2\sum_t p(t)^2/N=KE/M$. [The implementation](../src/clock_labels.py) uses $Kp(t)$ as its array of totals. No list of optimal predictors for every shift is needed.

The identity shift has $p=1$. The opposite pair contributes one other shift of weight $1/K$. Neighbors in the odd length cycle contribute two shifts of weight $1/(2K)$ each. Substitution gives the two displayed thresholds. Lagrange rules out an index-$K$ subgroup.

## 2. A subgroup with as yet unknown index

Assume $L<T_K$. In both parities $E/M=L/K<5/36$ (use $K\ge6$ for even $K$). The [overlap triangle inequality](../formal/Arithmetica/CellOverlap.lean) makes $1-p$ subadditive under multiplication. Also $p$ is symmetric under inversion. The [rounding lemma](../formal/Arithmetica/SeventhGap.lean) therefore gives a subgroup $H$ with $p>5/8$ inside and $p<2/9$ outside. Its hypotheses hold directly for our class average.

Write $B=|H|$, $h=N/B$, and measure both defects in units of $B$,

$$
x=\frac1B\sum_{t\in H}(1-p(t)),\qquad
y=\frac1B\sum_{t\notin H}p(t),\qquad e=E/B .
$$

Then $1-x+y=M/B=h/K$, $L=K^2 e/h$ and
$$
\frac58(x+y)\le e<\frac5{36}(1-x+y).
$$
In particular $x+y<2/7$. This last small interval will eliminate all but neighboring indices.

## 3. Odd index halves the cost of the exterior square

For $t\in H$, write $t=u(u^{-1}t)$ and average the triangle inequality over $u\in H$. Thus $1-p(t)\le2x$. For $t\notin H$, averaging $p(tu)\ge p(t)-(1-p(u))$ over $u\in H$ gives $p(t)\le y+x$. For **odd** $h$ we can do better,

$$
p(t)\le y/2+2x\qquad(t\notin H).
$$

If $t$ normalizes $H$, then $tH$ and $t^{-1}H$ must be distinct. Otherwise $tH$ has order two in the normalizer modulo $H$, whose order divides $h$. Averaging on those two disjoint cosets gives $p(t)\le y/2+x$.

If $t$ does not normalize $H$, there is $w\in H$ with $wtH\ne tH$, since otherwise $t^{-1}Ht\subseteq H$ and the sizes agree. For any $u\in H$, the cosets $utH$ and $uwtH$ are disjoint outside $H$. Consequently the mean over independent uniform $u,v\in H$ of $p(utv)+p(uwtv)$ is at most $y$. Each summand averages at least $p(t)-2x$, since $uw$ is also uniform in $H$. This proves the estimate without any normality assumption on the recovered subgroup.

Taking $c=1/2$ if $h$ is odd and $c=1$ otherwise, bound the squares of the defects on both regions by their respective maxima times their sums. We obtain
$$
e\ge x+y-2x^2-2xy-cy^2.
$$

## 4. Only the adjacent index can attain the obstruction

If $h>K$, let $j=h-K$ and $b=j/K=y-x$. Substituting $y=x+b$ gives
$$
e\ge b-cb^2+x\big[2-2x-2y-c(y+b)\big]\ge b-cb^2.
$$
The bracket is positive since $b\le y$ and $x+y<2/7$. Hence
$$
L\ge j\frac{1-cb}{1+b}.
$$
When $j\ge2$ the right side exceeds $2(5/7)/(9/7)>1$. For $j=1$ this is $(K-c)/(K+1)$. The parity of $h=K+1$ makes this exactly $T_K$.

If $h<K$, let $j=K-h$ and $b=j/K=x-y$. Using $c\le1$ gives
$$
e\ge b-2b^2+y\big[2-4b-2x-3y\big]\ge b-2b^2 .
$$
Indeed $4b+2x+3y=6x-y\le6(x+y)<2$. Therefore
$$
L\ge j\frac{1-2b}{1-b}.
$$
For $j\ge2$ this exceeds $6/5$. For $j=1$ the bound is $(K-2)/(K-1)$, at least $(K-1/2)/(K+1)$ for $K\ge5$. All wrong indices contradict $L<T_K$. Thus $h=K$.

## Evidence boundary

[Lean](../formal/README.md) checks individual ingredients including the loss identity, overlap conditions, rounding lemma and [nine scalar comparisons](../formal/Arithmetica/IndexGap.lean). The two-coset averaging argument, combining the ingredients, and the parity examples are written mathematics. The [finite checks](evidence.md) include direct comparisons against conditional predictions. An index-$K$ subgroup need not identify the observed labeling. Equality with the threshold does not even imply divisibility.

For a different setting, see [Ioana, Lemma 2.2](https://arxiv.org/pdf/2008.00554#page=4), on almost permuted partitions of finite quotients under expansion assumptions. The finite threshold here refers to normalized squared prediction error for all announced actions. No priority claim.
