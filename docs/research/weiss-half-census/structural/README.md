# Structural conditions for the Weiss half-graph problem

In the frozen Lean4Human problem, a half graph is a simple graph for which exactly half of the spanning subgraphs are connected. This package proves two structural conditions for that predicate. Both have passed strict Lean compilation and their own kernel replay. [Frozen Target.lean](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean)

- `WeissExecutableCount.half_delete_vertex_connected` formalizes the cut-vertex exclusion in Ming-Chih Kao’s Theorem 1. If a vertex separates a graph into two parts and each has another vertex, a spanning edge choice is connected exactly when its restrictions are connected on both parts. The connected fractions multiply. Each factor is strictly below one, because the empty spanning edge choice is disconnected. A product of two fractions with power-of-two denominators can equal one half only if each numerator is a power of two. Here each factor would then be at most one half, a contradiction. The Lean proof constructs the two parts from a component of the graph after deletion. Its conclusion also covers the two-vertex case, where deletion leaves a singleton. [Kao, v0.2.0, Theorem 1](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#1-blocks)
- `WeissExecutableCount.double_connectedCount_lt_insert` proves strict monotonicity under insertion of a new edge joining distinct vertices of a connected graph. Each previously connected edge choice is still connected with and without the inserted edge. A spanning tree containing the inserted edge gives an additional choice whose deletion of that edge disconnects the tree. The corollary `proper_supergraph_of_half_above` places every proper simple supergraph of a half graph strictly above one half. The Lean proof uses Mathlib’s extension of an acyclic subgraph of a connected graph to a spanning tree. [Mathlib, Acyclic.lean at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean)

## Replay

The original runs used Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The frozen target SHA-256 is `d03edcb053ae0754457357af290c3fb93ca24b5792b2497ce4f4474142919227`. The three direct inputs and their source SHA-256 digests are in `dependencies.sha256`. They come from the existing proof layers for the same target.

From the pinned Lake environment, point `LEAN_PATH` at the compiled earlier proof layers, change into this directory, and run `sh replay-structural.sh`. The companion check logs record the original strict Lean calculations and individual `leanchecker` replays.

| Module | Compiler wall seconds | Checker wall seconds |
| --- | ---: | ---: |
| WeissCutVertex | 29.48 | 41.07 |
| WeissStrictMonotonicity | 41.94 | 73.30 |

Each command exited zero. The printed conclusions depend on `propext`, `Classical.choice` and `Quot.sound`.

## Scope and attribution

Philip Weiss posed the [original MathOverflow question](https://mathoverflow.net/questions/516850) and reported the small-order census. Ming-Chih Kao proved the cut-vertex exclusion and published the census witnesses. The cut-vertex module checks Kao's exclusion against the frozen Lean predicate using a direct two-block decomposition. The monotonicity module formalizes the spanning-tree argument for a strict increase. The structural lemmas give necessary conditions for a half graph and leave the remaining exhaustive Lean classifications open.

The two Lean modules and their replay support are original additions released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Earlier inputs retain their existing terms.
