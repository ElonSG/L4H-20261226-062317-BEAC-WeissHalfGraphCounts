# Order at most twelve for maximum degree four

The Lean theorem `WeissExecutableCount.half_degree_at_most_four_order_le_twelve` bounds the order of a half graph of maximum degree at most four. It uses the earlier order bound of thirteen and excludes the sole remaining order by treating its degree profiles and then its regular case. Kao’s Theorem 2′(a) gives the bound fourteen via the degree sum in its proof. [Kao, Theorem 2′(a) and proof](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L114-L146)

## Degrees below four

Let $D=\sum_v(4-d_v)$ and let $\ell$ count the vertices of degree below four. Every degree is at least two. For $4\le \ell\le 7$, there are at least $26-\ell$ edges. A selected matching edge rules out at most seven edges, including itself. Since $7(7-\ell)<26-\ell$, greedy selection gives a matching of size at least $8-\ell$. When $\ell\ge8$, the empty matching suffices. With $m+\ell\ge8$, the squared cut bound divided by the square of the number of all edge subsets is at most $(15/16)^{13}(14/15)^8<1/4$, the half-graph threshold.

For $1\le\ell\le3$, we have $D\le6$. Let $C$ be an odd component after deleting a nonempty vertex set $S$, and write $D_C=\sum_{v\in C}(4-d_v)$. The proof establishes

$$
|C|+2|\partial C|+2D_C\ge9.
$$

For orders one and three, the degree identity $4|C|=2e(C)+|\partial C|+D_C$ and the bound on $e(C)$ give the estimate. At odd orders five and above, connectivity gives a boundary edge. When $D_C=0$, the degree identity forces the boundary size to be even, so there are at least two. Summing the estimate over the $q$ odd components yields $9q\le13+7|S|+2D$.

Add one universal vertex and apply Tutte's theorem. A set violating Tutte's criterion must contain the added vertex. If its other vertices form a nonempty set $S$, parity would give $q\ge|S|+3$. The preceding budget would imply $27+2|S|\le13+2D\le25$. The deletion of just the added vertex leaves one odd component by connectivity. Therefore the augmented graph has a perfect matching, which gives a six-edge matching in the original graph. For $\ell\ge2$ this gives $m+\ell\ge8$. When $\ell=1$, the degree sum forces the low-degree vertex to have degree two. Its sharper factor gives $(15/16)^{13}(14/15)^6(4/5)<1/4$.

## Four-regular graphs

The proof uses Hall’s theorem twice to obtain vertex-disjoint spanning cycles. First match each edge to one of two slots at one of its endpoints. For any collection of edges, double-count incidences to see that its size is at most twice the number of incident vertices. Hall's condition follows. There are equally many edges and slots, so the matching orients every edge and gives each vertex indegree and outdegree two. Then match outgoing vertices to incoming vertices along the directed edges. Another incidence count gives Hall's condition. This produces a permutation, whose cycles have length at least three because the graph is simple and an edge has only one orientation.

Keep cycles of length at most five. Split any longer cycle into consecutive paths, each on two to five vertices. In a four-regular graph, a block with internal degree $d(v)$ has $4-d(v)$ independent boundary slots at vertex $v$. Its squared cut factor counts pairs of admissible inside selections for each boundary selection. A selection is admissible when each connected inside component meets the boundary selection.

The squared factor can only decrease when one boundary slot at each of two vertices is replaced by an induced chord. For fixed choices of the other boundary slots, let $f_{ij}$ be the old inside counts for the four patterns on the two slots and $g$ the new count. The two inequalities are

$$
g\le f_{00}+f_{11},\qquad g\le f_{10}+f_{01}.
$$

For the first inequality, a valid chord-off choice is valid with pattern $00$. Removing a selected chord can split a component into at most two pieces, and marking both endpoints makes the resulting choice valid with pattern $11$. For the second inequality, a valid chord-off choice works with either one-endpoint pattern. For a valid chord-on choice, at most one of the pieces that would be joined by the chord can lack an existing boundary hit. At least one one-endpoint pattern works. If both chord choices are valid for the same selection of other inside edges, they can use distinct patterns. Squaring, adding and applying $(x+y)^2\le2(x^2+y^2)$ gives $g^2\le\sum_{i,j}f_{ij}^2$. Lean sums this inequality over the choices of the other boundary slots. Consequently the bare paths and cycles give upper bounds even when the induced blocks have additional edges.

The exact squared path factors for orders two through five are $210,2978,42210,598254$. The cycle factors for orders three through five are $2844,40350,571932$. There are ten partitions of thirteen into integers at least three. With the selected path splits, the largest product comes from the cycle lengths six and seven, using paths on two, four, two and five vertices. Lean checks that four times this product is $4{,}454{,}505{,}956{,}376{,}000<16^{13}=4{,}503{,}599{,}627{,}370{,}496$. A four-regular half graph on thirteen vertices would have twenty-six edges and force the opposite inequality.
