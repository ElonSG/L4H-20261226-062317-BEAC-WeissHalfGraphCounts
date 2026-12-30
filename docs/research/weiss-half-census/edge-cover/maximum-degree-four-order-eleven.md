# Order at most eleven for maximum degree four

The theorem `WeissExecutableCount.half_degree_at_most_four_order_le_eleven` excludes order twelve from the previous order bound. It combines the degree-deficit matching argument with a partition of every four-regular graph on twelve vertices into blocks whose cut-energy product is too small for the half condition. [Order-thirteen exclusion](maximum-degree-four-order-twelve.md)

## Nonregular graphs

Let $\ell$ be the number of vertices of degree below four and $D$ the sum of the degree deficits. A half graph of order twelve has minimum degree two, so $D\le2\ell$ and there are at least $24-\ell$ edges.

The boundary-refined matching inequality already excludes any matching of size $m$ with $m+\ell\ge9$. When $\ell\ge9$, take the empty matching. For $6\le\ell\le8$, a greedy matching has at least $9-\ell$ edges because $7(8-\ell)<24-\ell$.

For $1\le\ell\le5$, add two universal vertices. If one remains after a deletion, the remaining graph is connected, and the parity of the augmented order excludes a Tutte violation. If both are deleted along with a nonempty set $S$ of original vertices, a violation would give $q\ge |S|+4$ odd components. The earlier cut estimate gives $9q\le12+7|S|+2D$. Since $D\le10$, these inequalities are incompatible. If no original vertex is deleted, the remaining graph is the connected graph we started with. A perfect matching in the augmented graph therefore gives a matching with at least five original edges. This suffices for $4\le\ell\le5$.

When $2\le\ell\le3$ and one vertex has degree two, use the factor $4/5$ of that low vertex and the factor $14/15$ of a distinct low vertex, relative to the degree-four singleton factor. The upper bound is at most $(15/16)^{12}(14/15)^6(4/5)<1/4$. Parity rules out $\ell=3$ with all low degrees equal to three. When $\ell=1$, parity forces the low degree to be two and $D=2$. The odd-component cut estimate gives a perfect matching directly at this deficit, so the same strict bound applies.

The remaining profile has two degree-three vertices and ten degree-four vertices, again with $D=2$ and a perfect matching. For a matched pair with $j=0,1,2$ degree-three endpoints, the exact squared factors are $210,94,42$. Each is at most $210(9/20)^j$. The whole product is at most $210^6(9/20)^2$, below $(2^{22})^2$, which the half condition would require for a graph with twenty-three edges.

## Four-regular graphs

The spanning cycle construction from the previous bound applies. Inside an induced block of a four-regular graph, each vertex of internal degree $d$ has $4-d$ boundary slots. The chord-slot comparison applies whenever the larger internal graph has maximum degree four, including the six-vertex templates below. Lean computes the required coefficients by a bit-mask reachability calculation and proves that this calculation agrees with the block cut condition.

If all cycles have length at most six, keep each cycle as a block. The square factors of bare cycles of lengths three through six are $2844,40350,571932,8106174$.

Otherwise, the lengths are $3+9$, $4+8$, $5+7$, or $12$. In the first three cases, the larger cycle has an internal chord. Indeed, with only two internal neighbors at every vertex of the larger cycle, each vertex would need two neighbors in the smaller cycle. The smaller cycle, whose vertices already have two internal neighbors, has too few available incidences. Every chord in the larger cycle fits within five consecutive vertices. Keep this five-vertex path with its chord, the remaining path in the larger cycle, and the smaller cycle. The square factor of the five-vertex path with one chord is at most $577016$.

In a spanning twelve-cycle, each vertex already has its two cycle neighbors and can have at most one antipodal neighbor. The fourth neighbor gives a chord within six consecutive vertices. Split the cycle into that six-vertex path and the complementary six-vertex path. Their induced subgraphs have equal numbers of edges, by their equal degree sums and shared cut size. Both paths therefore have at least one chord. The square factor of a six-vertex path with one chord is at most $8216258$.

The largest quadrupled product over the nine possible cycle-length partitions is $277{,}342{,}278{,}787{,}200$, for $4+8$. All are below $16^{12}=281{,}474{,}976{,}710{,}656$. A four-regular half graph on twelve vertices has twenty-four edges and would require the opposite inequality.
