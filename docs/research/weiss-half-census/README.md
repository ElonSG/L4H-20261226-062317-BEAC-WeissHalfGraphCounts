# Independent replay of the Weiss census witnesses

This check concerns Lean4Human BEAC. The frozen target declares one complete isomorphism-class census in orders one to ten. The published source is Philip Weiss's first version of MathOverflow 516850. Its final paragraph gives all ten counts, and the pinned supplementary repository supplies 18 graph6 rows for them. The site target SHA-256 is d03edcb053ae0754457357af290c3fb93ca24b5792b2497ce4f4474142919227, matching the admitted source. [Original question](https://mathoverflow.net/questions/516850) · [Frozen target](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean) · [Pinned graph6 witnesses](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n_le_10.g6)

The independent Rust replay decodes each row and computes its exact connected-spanning count. For a vertex set $S$, subtract from the number of all spanning subgraphs the terms indexed by every proper subset $T\subsetneq S$ containing its first vertex. Each term is the connected count on $T$ times the unrestricted count on $S\setminus T$. This partitions the disconnected subgraphs according to the component of the first vertex. The replay also tests adjacency-preserving bijections between every same-order pair of listed graphs, with a degree constraint at each step. The order-two single edge has count one, the triangle has count four, and the order-seven positive control with 13 edges has count 4096. All 18 rows pass and are pairwise nonisomorphic.


An independent loop over every labeled simple graph checks completeness to order seven. It finds 1260 labeled witnesses in one class at order seven. A second enumeration starts from the singleton and extends each preceding isomorphism-class representative by every possible neighborhood of a new vertex. Deleting any vertex shows that this covers the next order. Graphs are bucketed by the multiset of pairs consisting of a vertex degree and the multiset of its neighbors’ degrees. Two candidates in a bucket are merged only after an exact adjacency-preserving bijection. This proves completeness through order nine in the replay, including one class at order eight and two at order nine. At order ten the replay verifies the twelve reported witnesses and their pairwise nonisomorphism.

Lean checks that the frozen count of spanning subgraphs is the power of two determined by the edge count, that a half graph is connected, and that a bridge must occur in every connected spanning subgraph. These are elementary reductions for checking the finite census. The Rust enumeration uses a written completeness argument.

Left to Solve's merged statement register concerns infinitely many orders and provides no finite completeness proof for this target. Its recorded order-11 constructions lie beyond this target. The Lean4Human combined index showed only the closed admission PR on the replay date. [Census method](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md) · [Different infinitude target](https://github.com/lefttosolve2/open-math-agents/pull/346923)

Run the replay from this directory.

```sh
rustc --edition=2021 -D warnings -O -C overflow-checks=yes census-extension.rs -o census-extension
./census-extension half_n_le_10.g6 9
```

Obtain the graph6 input from Ming-Chih Kao's pinned dataset linked above, saving it as half_n_le_10.g6 before running the commands. Its SHA-256 is shown below. Kao published the input census and the least-vertex component recurrence. This replay uses a separate Rust implementation and an independent vertex-extension classification instead of nauty's generator.

Use the frozen Lean target from the topic root, and compile WeissCensusBasics.lean with Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The replay uses strict compilation and leanchecker. The Rust check covers the final class counts through order nine. This does not claim that all 10-vertex witnesses have been found.

Codex (GPT-6) implemented the independent enumeration and proved the Lean lemmas. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

SHA-256 of the pinned graph6 input is d3da73cac95a9843d998dcf930a23fdbc7d014cbef4e8d12118ffa3c6bcda527.

Two further Lean modules verify the combinatorial coverage used by the generator. Removing the final vertex and recording its neighborhood reconstructs every labeled graph, and an isomorphism of the smaller graphs transports that neighborhood to an isomorphism of the extensions. Relabeling also preserves the two frozen spanning counts. Compile WeissVertexExtension.lean and WeissIsomorphism.lean using the same frozen Target.lean and environment. Both passed leanchecker.
