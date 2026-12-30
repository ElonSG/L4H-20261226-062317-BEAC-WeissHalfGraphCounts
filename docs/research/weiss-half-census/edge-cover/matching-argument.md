# Matching refinement for half graphs

## Checked prior work

Ming-Chih Kao's v0.2.0 release and `main` both resolve to `b3377d297f48378a8538cb7d327803c33ad64bb6`. Theorem 2′(c) gives $\sum_v2^{-d(v)}\le(8/5)\ln2$ for a half graph of order at least four. For maximum degree three the left side is at least $n/8$, so $n\le8$. Section 4 confirms the complete small-order catalogue. [Kao, Theorem 2′](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L114-L146) · [Section 4](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L193-L203) · [Published data](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n_le_10.g6)

The pinned catalogue SHA-256 is `d3da73cac95a9843d998dcf930a23fdbc7d014cbef4e8d12118ffa3c6bcda527`. The sole order-seven graph `FUxuo` decodes to edge mask `899546` and degrees $4,4,3,4,4,3,4$. The sole order-eight graph `GEjeno` decodes to edge mask `66428248` and degrees $5,4,3,4,3,4,4,5$. Both exceed degree three. Kao's theorem and catalogue therefore imply $n\le6$ for subcubic half graphs. Because the same catalogue has zero half graphs at orders four through six, they in fact imply $n\le3$. The new work concerns a structural proof and the reusable matching inequality.

The checked Lean census has `WeissExecutableCount.order_seven : weissClasses 7 1` and `WeissExecutableCount.order_eight : weissClasses 8 1` and uses the corresponding witnesses. The order-eight Lean source constant is `source8 := 66428248`. These exact counts supply an independent way to exclude the two orders after evaluating and transporting the witness degree bounds. [Lean census checkpoint](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/issues/2#issuecomment-8210920550)

On Dec 30, 2026 UTC, MathOverflow returned zero answers and its comments endpoint returned no comments. Index searches at GitHub and Crossref found no later relevant result in the queries used. OpenAlex returned HTTP 429. These searches leave global priority open. [Weiss's original question](https://mathoverflow.net/questions/516850)

## Structural argument

Let $M$ be a matching of a simple graph $G$, and let $C(G)$ count connected spanning edge sets. For $uv\in M$ put $a=d(u)-1$ and $b=d(v)-1$. Sum over each matching edge before the other coordinates. For fixed other edges, its two vertex factors combine to $1+I_uI_v$. Edges outside $M$ are each incident with exactly two distinct blocks after contraction. The Cauchy–Schwarz argument for two supports gives

$$
C(G)^2\le
\prod_{uv\in M}\bigl(2^{a+b}+3(2^a-1)(2^b-1)\bigr)
\prod_{w\text{ unmatched}} (2^{d(w)}-1).
$$

The computation of each local norm is the same as in the one-edge result. The finite product inequality specializes Finner's general product-space inequality. [Finner, 1992](https://doi.org/10.1214/aop/1176989534)

At seven or eight vertices with maximum degree three, the degree-product inequality excludes a vertex of degree at most one and excludes three vertices of degree two. Use $4(1/2)(7/8)^6<1$ and $4(3/4)^3(7/8)^4<1$, which also hold with each exponent increased by one. The Lean proof reuses the checked minimum-degree theorem `half_degree_at_least_two` for the first exclusion. Parity of the degree sum then gives one degree-two vertex at order seven, and zero or two at order eight.

For order seven, choose an edge at the degree-two vertex. Its removal along with the other edges at its endpoints uses four of the graph's ten edges. A second matching edge exists on the remaining vertices, all of degree three. The two-edge estimate is $17\cdot43\cdot7^3=250{,}733<2^{18}$, contradicting the square of the half-count.

For order eight with two degree-two vertices, choose an edge at one of them. If it joins the other then the one-edge estimate is $7^7=823{,}543<2^{20}$. If it joins a cubic vertex then the estimate is $17\cdot3\cdot7^5=857{,}157<2^{20}$. In the cubic case, the graph has twelve edges, and choosing an edge discards at most five candidates from its endpoints. There are three edges in a matching by greedy selection. The estimate $43^3\cdot7^2=3{,}895{,}843<2^{22}$ again contradicts the square of the half-count.

Together with the independently checked structural exclusion of orders nine and ten, this gives the stated order bound without relying on the census.
