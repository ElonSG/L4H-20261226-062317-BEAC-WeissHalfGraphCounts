# Maximum degree four and the half condition

Lean proves \(n\le13\) for a half graph with maximum degree at most four. The argument uses the partition bound and Tutte's matching theorem. Kao's Theorem 2′(a) gives \(n\le14\). Its AM–GM step bounds \(\mu-\lambda\) below by \(\sum_v (2^{-d(v)}-d(v)4^{-d(v)})\). Each term is at least \(3/64\) when the degree is at most four, and \(\log 2<45/64\). [Checked theorem](WeissQuarticOrderBound.lean) · [Kao, Theorem 2′(a)](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L114-L146)

## The normalized bound

Write \(n=|V(G)|\), and take a matching of size \(m\). All vertices have degree at least two for a half graph of order at least fourteen. The squared connected-count bound assigns a singleton of degree \(d\) factor \(2^d-1\), and a matched pair of degrees \(a,b\) factor \(Q(a,b)=2^{a+b-2}+3(2^{a-1}-1)(2^{b-1}-1)-1\). For \(2\le a,b\le4\) the largest ratio \(Q(a,b)/((2^a-1)(2^b-1))\) is \(14/15\), attained at \(a=b=4\). This implies
\[
\tfrac14\le(14/15)^m\prod_v(1-2^{-d(v)}).
\]
Let \(\ell\) be the number of vertices of degree smaller than four. The right side is at most \((15/16)^n(14/15)^{m+\ell}\). If at least one vertex has degree two, it is at most \((15/16)^n(14/15)^m(4/5)\). [Checked degree-four scaling lemma](WeissQuarticScaling.lean)

For \(n\ge14\), the following sufficient conditions each contradict the bound.

- \(m+\ell\ge7\), because \((15/16)^{14}(14/15)^7=(210/256)^7<1/4\).
- \(m\ge4\) with a degree-two vertex, because \((15/16)^{14}(14/15)^4(4/5)<1/4\).
- \(n\ge17\) and \(m\ge5\), because \((15/16)^{17}(14/15)^5<1/4\).

## Nonregular graphs

A selected edge touches at most seven edges of a graph of maximum degree four. As long as the number of edges exceeds the sum of these incident-edge budgets, a disjoint matching edge remains.

When \(\ell\ge7\), the empty matching suffices. When \(3\le\ell\le6\), the graph has at least \(2n-\ell\ge28-\ell>7(6-\ell)\) edges. Greedy selection yields a matching of size \(7-\ell\). With one or two vertices of lower degree and at least one vertex of degree two, there are at least \(26\) edges, so a matching of size four exists. A unique lower-degree vertex must have degree two by parity of the sum of degrees.

The only remaining nonregular case has two vertices of degree three and \(2n-1\ge27\) edges. If the two vertices are adjacent, choose their edge first. It touches at most five edges. Choosing three further edges costs at most \(5+3\cdot7=26\), so a fifth edge remains. If the vertices are nonadjacent, first match each to a distinct neighbor. Each has three neighbors, so such a pair exists. These two edges together touch at most twelve edges. Two more edges cost at most \(12+2\cdot7=26\), leaving a fifth edge. Hence \(m+\ell\ge7\).

## Regular graphs

In a connected simple 4-regular graph, let \(S\) be a nonempty vertex set of size \(s\), and let \(q\) count the odd components of \(G-S\). Each component \(C\) has a positive even edge boundary \(\partial C\). A singleton has boundary four, and a three-vertex component has boundary at least six by simplicity. Thus every odd component satisfies \(|C|+2|\partial C|\ge9\). Summing over odd components uses at most \(n-s\) vertices and \(4s\) boundary edges. It follows that \(9q\le n+7s\). In particular, \(q\ge s+2\) implies \(n\ge2s+18\). [Checked odd-component budget](WeissQuarticTutte.lean)

For a connected 4-regular graph of order 14 or 16, a Tutte violator would have \(q\ge s+2\) by parity. The empty set gives no violation as the graph is connected of even order. The bound above excludes the other violations. Tutte's theorem gives a perfect matching.

For order 15, add a vertex adjacent to every original vertex. A Tutte violator in this 16-vertex graph must contain the added vertex because it is universal and the graph has even order. After removing the added vertex from the candidate set, write \(S\) for the remaining \(s\) vertices. If \(S\) is empty, the original connected graph gives only one odd component and the candidate set has size one. Otherwise a violation forces \(q>s+1\), and parity gives \(q\ge s+3\). The bound above implies \(15\ge2s+27\), impossible. A perfect matching in the augmented graph gives seven edges in the original one.

These matchings exclude regular orders 14 through 16. A 4-regular graph of order at least 17 has \(2n\ge34\) edges, so greedy selection gives five edges and excludes every remaining order.
