# Order at most ten for maximum degree four

`WeissExecutableCount.half_degree_at_most_four_order_le_ten` bounds the order of a half graph with maximum degree four. The previous theorem gives order at most eleven. The remaining case combines a degree-profile reduction with a five-vertex and six-vertex partition. [Previous bound](maximum-degree-four-order-eleven.md) · [Lean theorem](WeissQuarticOrderTen.lean)

## The two degree profiles at order eleven

Let $\ell$ count vertices of degree below four and let $D=\sum_v(4-d(v))$. The minimum degree is at least two. The boundary-refined matching bound for a matching of size $m$ excludes $m+\ell\ge10$. For $\ell\ge10$ the empty matching suffices. For $7\le\ell\le9$, a greedy matching gives $m\ge10-\ell$ because the number of edges is at least $22-\ell>7(9-\ell)$.

When $\ell\le6$, add three mutually adjacent universal vertices. Tutte's theorem gives a perfect matching in the augmented graph. A violating deletion would have to contain the three added vertices. If the deletion also contained a nonempty set $S$ of original vertices, parity would require at least $|S|+5$ odd components. The cut bound gives $9q\le11+7|S|+2D$ for this component count $q$, and $D\le2\ell\le12$, so the two inequalities are incompatible. The original graph is connected, which excludes a violating deletion containing only the added vertices. Restricting the perfect matching to original edges gives at least four edges.

The singleton factor at degree two is $4/5$ times the degree-four factor, and the singleton factor at degree three is $14/15$ times the degree-four factor. Each matched pair contributes at most another $14/15$ relative to the product of the singleton factors. These factors with four matching edges exclude $\ell=6$, $\ell=5$ (which requires a degree-two vertex by parity), and every profile with at least two degree-two vertices. At total deficit $D\le4$, the same Tutte argument with one universal vertex gives a five-edge matching. This excludes the remaining profiles with one degree-two vertex and $\ell=3$ or $1$, and with four degree-three vertices and no degree-two vertex. For $\ell=1$ the matching can be chosen to cover the low vertex by exchanging its neighbor's matched edge. For four degree-three vertices the matching covers at least three of them. Relative to the generic pair estimate, a matched endpoint of degree two contributes a further factor $6/7$, and a matched endpoint of degree three contributes $24/25$.

The two surviving profiles are four-regular and exactly two degree-three vertices with all others of degree four. [Checked degree-profile reduction](WeissElevenNonregularProfiles.lean)

## Finding a dense partition

A four-regular graph on eleven vertices has 66 unordered neighbor pairs counted with their centers. Since there are only 55 vertex pairs, some pair has two distinct common neighbors, giving a four-cycle.

For the second profile, keep the nine degree-four vertices. Their induced graph has degree sum at least 30 and maximum degree at most four. The inequality $\binom{d}{2}\ge3d-6$ gives at least 36 centered neighbor pairs. In the absence of a four-cycle, these must be the 36 distinct vertex pairs, so equality holds and all degrees are three or four with sum 30. Then each pair has a unique common neighbor. Every edge belongs to exactly one triangle, so each vertex has even degree because its incident edges partition into pairs from these triangles. The degree sum forces some degree to be three, a contradiction.

In either profile we have a four-cycle whose vertices all have degree four. A chord and one edge to an outside vertex give a five-vertex set with at least six edges. If the cycle has no chord, its eight outgoing edges reach at most seven outside vertices. Adding one that receives at least two again gives six edges. The complementary six vertices induce at least seven edges. Indeed, if $A$ is the five-vertex block and $D_A$ its deficit, the number of edges in the six-vertex block minus the number in $A$ is $2+D_A-D/2$. Here $D$ is zero or two. [Four-regular partition](WeissQuarticElevenDenseBlocks.lean) · [Two degree-three vertices](WeissElevenTwoLowDense.lean)

## Bounding the cut energy

For a block, the local factor counts the internal edge choices for which every component meets a selected edge crossing its boundary. The sum of squares of that factor over boundary choices is the block cut energy. Every boundary edge occurs in exactly two factors. The finite Cauchy–Schwarz partition inequality therefore bounds the square of the full connected spanning count $C$ by the product of the block energies.

Fix the selections at the other boundary slots and let $x$ and $y$ count the local choices without and with a boundary hit at one vertex. Then $x\le y$. With $c$ slots available at that vertex, the contribution is $x^2+(2^c-1)y^2$. For $c\ge1$, removing one slot at least halves the upper bound because

$$
2\bigl(x^2+(2^{c-1}-1)y^2\bigr)\le x^2+(2^c-1)y^2.
$$

Starting with $4-d_{\mathrm{internal}}(v)$ slots at each vertex, remove a total of $D$ slots across the two blocks to obtain the actual capacities. Thus $2^DC^2$ is bounded by the product of the two template energies at capacity four. [Checked deficit scaling](WeissDeficitMarkedEnergy.lean)

The five-vertex energy is at most $553{,}250$ for graphs with at least six edges. The six-vertex energy is at most $7{,}923{,}444$ for graphs with at least seven edges. Lean reduces to the minimum permitted number of internal edges using template monotonicity. It checks the permutation certificate for each eligible edge mask and computes the energies on six and 22 representatives, respectively. The energy computation agrees with the cut condition by the checked bit-mask reachability argument.

If the graph is half and has $e$ edges, then $2C=2^e$ and $D+2e=44$. The two bounds give

$$
2^{44}=4\cdot 2^D C^2
\le4\cdot553{,}250\cdot7{,}923{,}444
=17{,}534{,}581{,}572{,}000
<17{,}592{,}186{,}044{,}416=2^{44}.
$$

This excludes order eleven. [Five-vertex energy](WeissDenseFiveEnergyBound.lean) · [Six-vertex energy](WeissDenseSixEnergyBound7.lean) · [Checked contradiction](WeissElevenDensePartitionExclusion.lean)

## Comparison with the published catalogue

Kao's v0.2.0 reports an exhaustive order-eleven census with 61 graphs. The 18 graphs in the degree-two list have at least 27 edges each, and the 43 graphs in the minimum-degree-three list have at least 24 edges each. A graph of order eleven and maximum degree four has at most 22 edges. The two published lists therefore agree with the order-eleven exclusion. The Lean proof derives the exclusion from the degree conditions and the block bounds. [Census procedure](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L204-L225) · [Degree-two list](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n11_deg2.g6) · [Minimum-degree-three list](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n11_mindeg3.g6)

The eleven-vertex prefilter can be evaluated exactly in IEEE binary64. For each set of at most five vertices, the denominator of the component probability divides $2^{40}$. The union-bound sum contains at most 1,023 terms, so the integer numerator of every partial sum on the $2^{-40}$ grid is below $2^{50}$. The Bonferroni sum uses singletons, pairs, and disjoint intersections whose union has at most four vertices. These probabilities have denominators dividing $2^{34}$, and all partial sums have integer numerators of magnitude below $2^{45}$ on that grid. The rounded cutoffs remain on opposite sides of $1/2$. This arithmetic check complements the independent exact count and isomorphism checks on the listed graphs. [Prefilter implementation](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/code/census.c#L34-L45)

Kao's catalogue lists twelve examples at order ten. Each has at least 22 edges, so each has maximum degree greater than four. The separately checked witness package proves existence and nonisomorphism for those twelve graphs. [Ten-vertex witness table](../order-ten/WeissTenWitnesses.md)
