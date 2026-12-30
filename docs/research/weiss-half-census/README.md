# Independent replay of the Weiss census witnesses

This check concerns Lean4Human BEAC. The frozen target declares one complete isomorphism-class census in orders one to ten. The published source is Philip Weiss's first version of MathOverflow 516850. Its final paragraph gives all ten counts, and the pinned supplementary repository supplies 18 graph6 rows for them. The site target SHA-256 is d03edcb053ae0754457357af290c3fb93ca24b5792b2497ce4f4474142919227, matching the admitted source. [Original question](https://mathoverflow.net/questions/516850) · [Frozen target](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean) · [Pinned graph6 witnesses](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n_le_10.g6)

The independent Rust replay decodes each row and computes its exact connected-spanning count. For a vertex set $S$, subtract from the number of all spanning subgraphs the terms indexed by every proper subset $T\subsetneq S$ containing its first vertex. Each term is the connected count on $T$ times the unrestricted count on $S\setminus T$. This partitions the disconnected subgraphs according to the component of the first vertex. The replay also tests adjacency-preserving bijections between every same-order pair of listed graphs, with a degree constraint at each step. The order-two single edge has count one, the triangle has count four, and the order-seven positive control with 13 edges has count 4096. All 18 rows pass and are pairwise nonisomorphic.


All labeled graphs through order seven were checked against the exact recurrence. At order seven the 1260 labeled witnesses form one class. The vertex-extension enumeration checks the full census through order ten. It enumerated 12,005,168 isomorphism classes at order ten and found twelve half-connected classes, exactly the twelve listed by Kao. The full run exited zero in 939.37 seconds. The replay under Rust checks every class representative; the accompanying Lean modules verify the graph-theoretic coverage and invariance arguments.

Lean checks that the frozen count of spanning subgraphs is the power of two determined by the edge count, that a half graph is connected, and that a bridge must occur in every connected spanning subgraph. These are elementary reductions for checking the finite census. The Rust enumeration uses a written completeness argument.

Left to Solve's merged statement register concerns infinitely many orders and provides no finite completeness proof for this target. Its recorded order-11 constructions lie beyond this target. The Lean4Human combined index showed only the closed admission PR on the replay date. [Census method](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md) · [Different infinitude target](https://github.com/lefttosolve2/open-math-agents/pull/346923)

Run the replay from this directory.

```sh
rustc --edition=2021 -D warnings -O -C overflow-checks=yes census-extension.rs -o census-extension
./census-extension half_n_le_10.g6 10
```

Obtain the graph6 input from Ming-Chih Kao's pinned dataset linked above, saving it as half_n_le_10.g6 before running the commands. Its SHA-256 is shown below. Kao published the input census and the least-vertex component recurrence. This replay uses a separate Rust implementation and an independent vertex-extension classification instead of nauty's generator.

Use the frozen Lean target from the topic root, and compile WeissCensusBasics.lean with Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The Lean replay uses strict compilation and leanchecker. The full classification here uses a separate exact Rust computation.

Codex (GPT-6) implemented the independent enumeration and proved the Lean lemmas. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

SHA-256 of the pinned graph6 input is d3da73cac95a9843d998dcf930a23fdbc7d014cbef4e8d12118ffa3c6bcda527.

Two further Lean modules verify the combinatorial coverage used by the generator. Removing the final vertex and recording its neighborhood reconstructs every labeled graph, and an isomorphism of the smaller graphs transports that neighborhood to an isomorphism of the extensions. Relabeling also preserves the two frozen spanning counts. Compile WeissVertexExtension.lean and WeissIsomorphism.lean using the same frozen Target.lean and environment. Both passed leanchecker.

WeissSmallOrders.lean proves the exact frozen class counts for orders one and two, using the frozen spanning predicate and WeissCensusBasics.lean. The two declarations passed kernel replay.

WeissExecutableCount.lean proves that enumerating all subsets of the edge set and filtering for connected graphs computes the frozen connected-spanning count. It also proves that the Boolean half test is equivalent to the frozen predicate and that every simple graph on the labeled vertex set arises from the enumerated edge sets.

WeissExecutableSmall.lean applies this equivalence to all edge sets on three and four vertices. At order three the triangle is the unique qualifying graph. At order four no graphs qualify. Lean's kernel evaluates both finite enumerations. The two declarations and the earlier modules establish the exact counts through four vertices.

Reproduce this check in the pinned Lean 4.35.0 environment of the topic. Put the frozen Target.lean and the three census modules WeissCensusBasics.lean, WeissExecutableCount.lean and WeissExecutableSmall.lean in one working directory. From the Lean environment, run the following command with that directory's absolute path in `proof_dir`.

```sh
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target WeissCensusBasics WeissExecutableCount WeissExecutableSmall
  do
    lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
      -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  leanchecker WeissExecutableSmall
' sh "$proof_dir"
```

Strict compilation and kernel replay both returned zero. Codex (GPT-6) developed the executable counting equivalence and the two new census proofs.

WeissLayersFive.lean proves that there are no qualifying graphs on five vertices. From the eleven four-vertex representatives it checks all 176 extensions by a new vertex, one for each possible neighborhood. Each certificate row supplies a vertex permutation to one of 34 five-vertex candidates. The checker proves that each map is a bijection and preserves adjacency. The coverage theorem then transports every five-vertex graph to a candidate, and the kernel checks that each candidate fails the half-connected test. The argument needs coverage even if a candidate repeats.

For the five-vertex replay put the frozen Target.lean and the required modules in one directory. Use the same Lean environment and replay command above with this module order, and run `leanchecker WeissLayersFive` at the end.

```text
Target WeissCensusBasics WeissExecutableCount WeissExecutableSmall
WeissIsomorphism WeissVertexExtension WeissIsoCompute WeissFastConnectivity
WeissExtensionCertificate WeissLayersFive
```

The clean compilation and kernel check returned zero. Codex (GPT-6) developed and checked the new vertex-extension certificates and connectivity proof.

WeissSixBounds.lean proves that there are no qualifying graphs on six vertices. Lean verifies all 1,088 extensions of the 34 five-vertex representatives, then excludes each of the 156 six-vertex candidates. For some of the denser candidates the proof verifies a strict lower bound above one half on a subgraph. Adding an edge preserves that strict bound because it at least doubles the count of connected spanning subgraphs and exactly doubles the count of all spanning subgraphs. The remaining candidates use the exact half test. The exclusions are checked in 39 batches.

Extend the five-vertex build order by WeissSixCoverage, WeissHalfMonotone, WeissPartialLayers and WeissSixBounds. Run `leanchecker WeissSixBounds`. Strict compilation and the separate kernel replay returned zero.

WeissOrderSevenWitness.lean proves existence at order seven using Kao's graph6 row FUxuo. The graph has 13 edges and the connected spanning count is exactly 4,096 out of 8,192. Splitting by the inclusion of the three designated edges gives counts 198, 478, 466, 584, 454, 596, 608 and 712. The checker verifies each count and sums them. For this witness, compile Target, WeissCensusBasics, WeissExecutableCount, WeissExecutableSmall, WeissFastConnectivity, WeissCountSplit and WeissOrderSevenWitness, with the flags specified above. Run `leanchecker WeissOrderSevenWitness`, which returned zero.

Lean certifies the exact class counts through order six and the existence of a qualifying graph at order seven. Uniqueness at order seven and the census upper bounds at orders eight through ten remain in progress. Codex (GPT-6) developed the six-vertex certificates, the split counter and the seven-vertex witness proof.
