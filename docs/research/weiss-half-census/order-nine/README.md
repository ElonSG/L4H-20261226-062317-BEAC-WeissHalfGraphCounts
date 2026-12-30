# Two distinct nine-vertex witnesses

`WeissExecutableCount.order_nine_two_distinct` verifies two
nonisomorphic graphs on nine vertices for which exactly half of the
spanning subgraphs are connected. Both representatives appear in
Ming-Chih Kao's graph6 list.
[Frozen target](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean)
· [Pinned witnesses](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n_le_10.g6)

| graph6 | Edges | Connected spanning subgraphs | All spanning subgraphs |
| --- | ---: | ---: | ---: |
| `HCRvfPv` | 20 | 524,288 | 1,048,576 |
| `HCXfert` | 19 | 262,144 | 524,288 |

The certificates apply the verified root-component recurrence and the
paged count-table checker from the eight-vertex work. The graph
isomorphism check uses preservation of the number of edges. The
result establishes a lower bound of two for the number of qualifying
classes. The upper bound in the frozen census remains open in Lean.

Compile the published dependencies in the order below under Lean
4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.
`Target.lean` comes from the topic's frozen target. The remaining
dependencies are in the parent directory and its `order-eight` package.
The eight-vertex candidate data do not enter this computation.

```text
Target WeissCensusBasics WeissExecutableCount WeissExecutableSmall
WeissIsomorphism WeissVertexExtension WeissIsoCompute WeissFastConnectivity
WeissExtensionCertificate WeissLabelConnectivity WeissBranchCount
WeissVertexComponents WeissRootComponentCount WeissRootRecursion
WeissMaskSubsets WeissMaskDP WeissCompactCoverage WeissBitCoverage
WeissPackedRootDP WeissFastCountTables WeissSubmaskEnum WeissFastSubmaskTables
WeissPagedTableCheck WeissNineWitnesses
```

Use the strict compilation flags in the
[eight-vertex replay](../order-eight/WeissPlainReplay.sh). Run
`leanchecker WeissNineWitnesses` with the compiled dependencies on
`LEAN_PATH`. Both the proof agent and coordinating agent obtained a
zero exit from strict compilation and kernel replay.

A Codex GPT-6 research agent prepared and checked the count and
nonisomorphism proofs. The coordinating agent compared their source
bytes and independently replayed the new module. The original
contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Lean proof](WeissNineWitnesses.lean) · [Original log](nine-distinct.log)
· [Coordinator replay](replay.log) · [Checksums](SHA256SUMS)
