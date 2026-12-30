# An edge-cover inequality for BEAC

The auxiliary Lean theorem `WeissExecutableCount.half_edge_cover_degree_bound` proves that every half graph \(G\) with at least two vertices satisfies

$$
2^{\sum_v d_G(v)}\le 4\prod_v(2^{d_G(v)}-1).
$$

Every connected spanning edge set is an edge cover. Write the edge-cover count as a sum of products of the vertices’ nonisolation indicators. Each edge affects exactly its two endpoints. Summing over one edge and applying Cauchy–Schwarz to its endpoint factors replaces each factor with the square root of the sum of its two squares. Repeating this operation gives the upper bound \(\prod_v\sqrt{2^{d_G(v)}-1}\) for the edge-cover count. Squaring and substituting the half identity gives the result. The proof uses the finite two-support case of the product-space inequality associated with Helmut Finner. The publication record and abstract were checked. The primary PDF endpoint did not return a readable edition. [Finner, 1992](https://doi.org/10.1214/aop/1176989534)

The Lean corollary `half_subcubic_order_le_ten` applies when every degree is at most three. It gives \(8^n\le4\cdot7^n\), which fails for \(n\ge11\). Ming-Chih Kao's Corollary 3(b) already gives the same bound \(n\le10\). His stronger Theorem 2′(c) gives \(n/8\le(8/5)\log 2<1.1091\), hence \(n\le8\), for a subcubic half graph of order at least four. The contribution here is a checked degree-product inequality and a different proof of the weaker corollary. The frozen BEAC target separately asks for exact isomorphism-class counts through order ten. [Kao, v0.2.0, Corollary 3(b)](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L64-L72) · [Kao, Theorem 2′(c)](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L114-L146) · [Weiss's original question](https://mathoverflow.net/questions/516850) · [BEAC research thread](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/issues/2)

### The case of ten vertices

Lean now proves `no_subcubic_half_order_ten` and its corollary `half_subcubic_order_le_nine`. The proof uses the same finite Cauchy–Schwarz inequality. If any vertex has degree at most two, then

$$
\prod_v\bigl(1-2^{-d_G(v)}\bigr)\le (3/4)(7/8)^9 < 1/4,
$$

since \(3\cdot 7^9=121{,}060{,}821<134{,}217{,}728=8^9\). The checked degree-product inequality requires this product to be at least \(1/4\) for a half graph. The Lean declaration `half_subcubic_order_ten_is_cubic` proves this reduction.

Choose an edge \(uv\). First sum over whether \(uv\) is selected. For each choice of the four other edges incident to \(u\) or \(v\), the new merged factor is \(1+I_uI_v\), where \(I_u,I_v\) indicate whether the two respective external edge sets meet the choice. There are nine external choices with both indicators one and seven with at least one zero. The sum of squares of the merged factor is \(9\cdot2^2+7=43\). Every remaining edge belongs to two distinct factors, since \(G\) is simple. The other eight factors each have squared sum seven. Thus the squared edge-cover count is at most \(43\cdot7^8=247{,}886{,}443\). A cubic graph on ten vertices has fifteen edges, and a half graph with fifteen edges has \(2^{14}\) connected spanning choices, whose square is \(2^{28}=268{,}435{,}456\). The reusable Lean lemma `merged_cover_product_bound` formalizes summing the chosen coordinate first and checks that every remaining coordinate still occurs in two factors. The resulting order bound is an alternative formal proof of a consequence of Kao’s stronger theorem.

## Matching bound and the cases of seven and eight vertices

Lean proves `connected_count_sq_le_matching_product` for a finite simple graph on at least two vertices and any matching. The theorem uses the squared local factor

$$
q(a,b)=2^{a+b}+3(2^a-1)(2^b-1)
$$

for each matched edge with endpoint degrees $a+1$ and $b+1$, and factor $2^{d(v)}-1$ for each unmatched vertex. The product bounds the square of the number of connected spanning edge sets. The proof first sums out the selected matching edges, then applies the finite two-support Cauchy–Schwarz inequality. The intermediate theorem `edge_cover_sum_le_partition_product` applies to arbitrary partitions of the vertices. [Finner, 1992](https://doi.org/10.1214/aop/1176989534)

Lean uses the estimate to prove `no_subcubic_half_order_seven`, `no_subcubic_half_order_eight` and `half_subcubic_order_le_six` for the frozen BEAC half-graph predicate. The proof uses degree counts, parity and greedy matching. Kao's Theorem 2′ and exact census already imply the stronger order bound of three. His sole order-seven and order-eight examples are `FUxuo` and `GEjeno` with maximum degrees four and five. The contribution here is the independent structural argument and the Lean inequalities. [Kao, Theorem 2′](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L114-L146) · [Exact census and catalogue](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L193-L203)

The exact unrestricted ten-vertex BEAC census is in progress. [Frozen BEAC target](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean)

[Full matching argument and prior-work comparison](matching-argument.md)

## Requiring connectivity across each block boundary

When the graph has at least three vertices, each matched pair is a proper subset of the vertices. Every connected spanning edge set meets the boundary of each pair. The local factor can therefore be set to zero on the empty boundary choice. Its square previously contributed one. The checked theorem `connected_count_sq_le_matching_boundary_product` uses $2^{a+b}+3(2^a-1)(2^b-1)-1$ for each matched pair, and again uses $2^{d(v)}-1$ for an unmatched vertex. The intermediate theorem `connected_count_le_partition_boundary_product` applies to any partition into nonempty proper blocks.

The finite two-support argument follows from Finner's general inequality by assigning each block weight $1/2$. Theorem 2.1 of Pelekis, Ramon and Wang states this version in terms of independent coordinates and a fractional matching. Each edge between blocks occurs in exactly two factors. [Pelekis, Ramon and Wang, Theorem 2.1](https://arxiv.org/pdf/1511.07204v1) · [Finner, 1992](https://doi.org/10.1214/aop/1176989534)

## Structural proof for maximum degree three

The checked theorem `WeissExecutableCount.half_subcubic_order_le_three` applies the matching bound to orders at least seven and treats orders four through six by degree profiles and relabeling. At order four, minimum degree two makes the complement a matching, with zero, one or two edges. At order five, the squared matching bound rules out three degree-two vertices. The remaining profile has one degree-two vertex, and its complement is $P_3 \sqcup K_2$. At order six, the matching bound rules out two degree-two vertices. A cubic graph on six vertices is $K_{3,3}$ if it has no triangle and a triangular prism otherwise.

Lean evaluates the connected spanning edge-set count only for these six isomorphism types. The counts are 38 for $K_4$, 14 for $K_4-e$, 5 for $C_4$, 52 for the complement of $P_3 \sqcup K_2$, 205 for $K_{3,3}$ and 198 for the prism. The proof compares each count with the half condition. Its dependency list uses the verified counting recurrence and the graph isomorphism lemma. Kao's Theorem 2′ and catalogue already imply the order bound. [Kao, Theorem 2′](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L114-L146) · [Kao, exact census](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L193-L203)

## Requiring each component to meet the boundary

The checked theorem `connected_count_le_partition_cut_product` requires a selected crossing edge for every nonempty subset of each block. The test is equivalent to requiring every selected internal component to meet a selected boundary edge. The squared local factor for a triangle with one boundary edge at each vertex falls from 247 to 220. The accompanying note gives the comparison with all-terminal network-reliability splitting and a checked four-cycle example for its shared-vertex test. [Cut bound and source comparison](cut-bound-note.md)

## Maximum degree four and block merging

For maximum degree at most four, Lean proves `half_degree_at_most_four_order_le_thirteen`. The matching inequality rules out nonregular graphs of order at least fourteen. For the remaining regular cases, Tutte's theorem gives the needed matchings at orders fourteen through sixteen, and the greedy matching bound applies above sixteen. [Degree-four proof](maximum-degree-four.md)

The checked merge inequality `block_cut_energy_coarsen_two_blocks` shows that merging two proper blocks can only reduce their contribution to the cut-product bound when the merged block is also proper. [Cut coarsening proof](cut-coarsening-note.md)

The theorem `half_degree_at_most_four_order_le_twelve` improves the order bound to twelve. It uses a degree-deficit form of the matching bound and a cycle partition of the regular case. The block estimate allows induced chords through a separate inequality for replacing two boundary slots with one inside edge. [Order-thirteen exclusion](maximum-degree-four-order-twelve.md)

The theorem `half_degree_at_most_four_order_le_eleven` further excludes order twelve. The four-regular case uses a chord from a long cycle and splits a spanning twelve-cycle into two six-vertex paths which both have chords. [Order-twelve exclusion](maximum-degree-four-order-eleven.md)

The theorem `half_degree_at_most_four_order_le_ten` excludes order eleven. It reduces to two degree profiles, finds a split into dense five- and six-vertex blocks, and bounds their cut energies after correcting for degree deficits. [Order-eleven exclusion](maximum-degree-four-order-ten.md)

## Reproduce

Use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run from the pinned topic's Lake environment.

```sh
lake env sh -c 'cd "$1" && sh replay.sh "$2"' sh "$package_dir" "$topic_checkout"
```

Here `package_dir` is this directory and `topic_checkout` is the pinned census checkout at commit `95fdd0173dcf7d219e0504079284040909bfe945`. The replay assembles the exact inputs into a fresh directory, checks their hashes and verifies every module independently. [Pinned prerequisite proof sources](https://github.com/ElonSG/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/tree/95fdd0173dcf7d219e0504079284040909bfe945/docs/research/weiss-half-census)

The included source `first-edge-cover-case.rs` enumerates the 128 edge subsets of a six-vertex example with degree sequence \((2,2,3,3,2,2)\). It reports 43 edge covers and 23 connected spanning choices. The squared edge-cover count \(1849\) is bounded by the degree product \(3969\). Run:

```sh
rustc --edition=2021 -D warnings -C opt-level=3 -C overflow-checks=yes first-edge-cover-case.rs -o first-edge-cover-case
./first-edge-cover-case
```

Codex (GPT-6) developed and checked the Lean proofs and ran the exact small example. The original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The referenced earlier inputs retain their terms.
