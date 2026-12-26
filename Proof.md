# From factor pairs to decreasing runs

For each positive integer $m$, let $P(m)$ be the least value of $a+b$
over positive integers $a,b$ with $ab=m$. This is [OEIS A063655](https://oeis.org/A063655).
Write $D=\{m\ge1:P(m)>P(m+1)\}$. Its increasing enumeration is
[A385812](https://oeis.org/A385812).

The following argument uses the indicated proved lemmas in
[Elementary.lean](A385812/Elementary.lean) and
[Transfer.lean](A385812/Transfer.lean). The external input is the
[affine product law](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/ElliottSolution.lean)
in the formalization of Brice Pouly's work.

## Squares and the enumeration

At a square $s^2$ the sides $s,s$ give $P(s^2)=2s$. Any pair with product
$s^2+1$ has sum at least $2\sqrt{s^2+1}>2s$. Thus a positive square
cannot lie in $D$, and positivity excludes zero. The Lean proof also
checks that the enumeration always returns a member of $D$. For each
prime $p\ge5$, $P(p)=p+1$ and the sides $2,(p+1)/2$ show that
$P(p+1)\le2+(p+1)/2<p+1$. This gives infinitely many members
independently of the density calculation. See `LR.nonsquare`.

## Preserving strict comparisons

For a large prefix $1\le m\le N$ put

$$
T=(1+2\log N)^{1/100},\qquad
Q_N(m)=\prod_{\substack{p\mid m\\ p\ \mathrm{prime}\\ p>e^T}}p,
\qquad S_N(m)=\log P(Q_N(m)).
$$

Two uniform estimates do the work.

1. Outside $o(N)$ exceptions,
   $S_N(m)\le\log P(m)\le S_N(m)+2T^2$.
   Indeed, the retained product divides $m$. On the good set the
   discarded factor has logarithm at most $2T^2$. Multiplying one side
   of a minimizing factor pair by that factor gives the upper bound.
   See `LR.Q_approx`, `LR.Q_rectangle` and `LR.bad_small_eventually`.
2. Uniformly in the position of an interval of width $2T^2$, it contains
   only $o(N)$ scores. See `LR.thin` for the divisor estimates giving
   this uniform bound.

Fix $J\ge1$ and $0<q<1/J$. The second estimate lets us cut the scores
into $J$ ordered bins, leaving gaps of width $2T^2$ at the boundaries.
For large $N$ each bin still represents at least $qN$ integers. By the
first estimate a good integer in a higher bin has strictly larger
semiperimeter than a good integer in a lower bin. See `LR.bins`.

## Hitting prescribed bins simultaneously

Fix $k\ge1$ and assign a bin to each of the shifts $m+j$, $0\le j<k$.
In the affine product law take slope one, translations $j$, constant
weight one and the same cutoff at every position. The test takes the
product of distinct retained primes, then tests the bin of the resulting
score. It ignores both sign coordinates. The one-position averages are
the bin frequencies.

`LR.dyadLaw_of_separate` implements this specialization on dyadic
intervals. `LR.box_of_dyadLaw` combines those intervals into a prefix
estimate. Subtract the exceptional sets at the $k$ positions and the
endpoints lost to the shifts. Since $k$ is fixed these losses are $o(N)$.
The resulting `LR.partition_law` gives at least $rN$ good starting
positions for every fixed $0<r<q^k$ and all sufficiently large $N$.
This step uses the joint law for all $k$ shifts together.

Both final files obtain the required `LR.Separate` from the imported
theorem `AffineElliott.Registration.separate`. Its dependency
`New.grh` is itself a proved declaration in the inspected graph.
Neither final theorem takes a distribution hypothesis.

## Runs, density and length conventions

**Runs.** For $L$ consecutive drops set $k=J=L+1$. Assign bin $L-j$
to shift $j$. A good occurrence exists by the positive lower bound.
All $L$ comparisons are then strict, giving a block of $L$ consecutive
members of $D$. This is `LR.runs`.

**Density.** Take $k=2$. There are $J(J-1)/2$ ordered pairs of distinct
bins with the first higher than the second. Their occurrences are
disjoint, and every good occurrence gives a drop. Reversing the order
gives equally many disjoint patterns forcing an increase. For each
orientation the lower limiting frequency is at least $J(J-1)r/2$.
Let $r$ approach $q^2$ from below and $q$ approach $1/J$ from below.
Both bounds reach $(J-1)/(2J)$. As $J$ grows, each approaches $1/2$.
A drop and an increase cannot occur at the same position, so the drop
frequency converges to $1/2$. See `LR.density` and [A385812.lean](A385812.lean).

**Length convention.** [A386525](https://oeis.org/A386525) counts terms
in a decreasing run of $P$. A block of $L$ drops gives $L+1$ terms.
Conversely, $L+1$ decreasing terms give $L$ consecutive members of $D$.
For lengths zero and one the comparisons are empty and one can take
a positive start. A nonempty set of positive starts has a least element.
[Bridge.lean](Bridge.lean) proves the two run predicates equivalent
and applies the shared run lemma directly. Its dependency check excludes
the A385812 main theorem.
