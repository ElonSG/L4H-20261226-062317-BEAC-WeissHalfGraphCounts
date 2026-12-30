# Lean verification of Kao's twelve-vertex witness

The graph6 entry ``KuX}BEVKci`_`` is the twelve-vertex example published by Ming-Chih Kao in v0.2.0. The Lean theorem `WeissExecutableCount.order_twelve_packed_catalogue_half` checks that its 30 edges have exactly 536,870,912 connected spanning subsets out of 1,073,741,824. The proof uses the same half-graph predicate as BEAC. [Kao's fixed graph6 input](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/data/half_n12_example.g6) · [Kao's catalogue discussion](https://github.com/koolkao/half-connected-graphs/blob/b3377d297f48378a8538cb7d327803c33ad64bb6/NOTE.md#L222-L225) · [Lean proof](WeissOrderTwelvePackedCatalogueWitness.lean)

The graph has edge mask `1753348099675388315`. Deleting the final vertex gives parent mask `23965842765117851` on eleven vertices, and its neighborhood has mask `48`. The Lean certificate checks the parent weights, the inverse for the subset convolution and the resulting count for this neighborhood. `WeissExecutableCount.packed_extension_connected_count` works for any finite parent size. [Convolution lemma](WeissPackedExtensionCount.lean)

Use Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. In the pinned Lake environment, with the compiled dependencies of the order-eight and order-ten packages on `LEAN_PATH`, run:

```sh
lake env sh -c 'cd "$1" && sh replay-twelve-witness.sh' sh "$package_dir"
```

Both modules passed strict compilation and independent `leanchecker` in a fresh directory. [Original run log](witness-cold.log) · [File manifest](source.sha256)

Codex (GPT-6) developed and checked the Lean proof. The original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
