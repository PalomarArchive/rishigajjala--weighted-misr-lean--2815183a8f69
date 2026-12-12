# An alternative way to choose the covering points

The main algorithm in [Median/Table.lean](Median/Table.lean) uses median lines. This alternative uses only integer scores to choose the points. Its analysis uses Theorem 3. The algorithm never solves a linear program.

Discard zero weights and return the empty set if none remain. Write $n$ for the number of remaining rectangles, $W$ for their maximum weight and $d_i=\lceil n w_i/W\rceil$. Thus $1\le d_i\le n$. Consider the at most $n^2$ points obtained by pairing a left edge with a bottom edge. Every nonempty set of rectangles containing a common point contains one of these points in its common intersection. Take the largest left and bottom coordinates among its members.

## The rule

Let $c_i$ count the visits to points in rectangle $i$, including repeats. Initially all counts are zero. Give $i$ the score

$$
 r_i=\begin{cases}
 2^{n-1-\lfloor c_i/d_i\rfloor} & c_i<nd_i,\\
 0 & c_i\ge nd_i.
 \end{cases}
$$

Visit a point maximizing the sum $M$ of the scores of its incident rectangles. Place $W/n^2$ there and update the counts. Stop when all scores vanish or after $12n^3$ visits. In fact all scores vanish by then. Each rectangle receives at least $nd_i W/n^2\ge w_i$.

## Why the rule works

Let $L$ be the optimum of the clique LP. The sum of all remaining rewards is the integer

$$
 \Phi=\sum_i\max\{0,(2d_i-(c_i\bmod d_i))r_i-d_i\}.
$$

A visit subtracts exactly $M$ from $\Phi$. Within a block of $d_i$ visits, the coefficient of $r_i$ drops by one. At a block boundary the next score halves, so the new term is $d_i r_i-d_i$ using the old score. This also holds for the last visit, when the old score equals one.

While $M>0$, the vector $r_i/M$ is feasible for the clique LP by the choice of candidate points. In particular $r_i\le M$. Hence

$$
 \Phi\le 2\sum_i d_i r_i
 \le 2n(L/W+1)M.
$$

Set $B=\lceil 2n(L/W+1)\rceil$. Since $L\le nW$, we have $B\le 4n^2$. In any $B$ consecutive visits each decrease is at least the final potential of the block divided by $B$. The potential therefore falls by at least half in each block. Initially $\Phi\le n^2 2^n<2^{3n}$, so integrality forces it to vanish within $3nB\le12n^3$ visits. The total price is at most

$$
 3nB\,W/n^2\le6L+9W\le2^{21}\mathrm{OPT}.
$$

The last inequality uses Theorem 3 and $W\le\mathrm{OPT}$. This is within the cost allowed by the common grid construction. The final approximation factor is again $2+\varepsilon$.

## Lean proof

- [Markers/Dual.lean](Markers/Dual.lean) reduces the continuum of points to the finite list.
- [Counting/Visits.lean](Counting/Visits.lean) defines the rule. [Decay/Solution.lean](Decay/Solution.lean) and [Counting/Energy.lean](Counting/Energy.lean) prove the potential identity.
- [Counting/Progress.lean](Counting/Progress.lean) and [Counting/Cover.lean](Counting/Cover.lean) prove the bounds on visits and price.
- [Rounding/Counters.lean](Rounding/Counters.lean) gives `MWISR.integerGridCertified`. [Counting/Solution.lean](Counting/Solution.lean) accounts for the score evaluations.
