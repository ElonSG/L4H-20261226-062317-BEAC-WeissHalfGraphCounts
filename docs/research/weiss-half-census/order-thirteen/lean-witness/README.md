# Lean certificate for the 13-vertex witness

`WeissExecutableCount.order_thirteen_half_exists` proves that some simple graph on 13 vertices has exactly half of its spanning edge sets connected. The concrete graph comes from the fixed graph6 input ``LhcIIMPOGF{`^A``. Its 31 edges give 2,147,483,648 choices. Exactly 1,073,741,824 choices give connected spanning subgraphs. [Frozen predicate](https://github.com/lean4human/L4H-20261226-062317-BEAC-WeissHalfGraphCounts/blob/2773ae09cfc1521c80d91af7349007a00506d9a2/lean/targets/proposition/Target.lean) · [Lean witness](WeissTwoRootWitness.lean) · [Input and independent counts](../README.md)

Delete the two nonadjacent roots 11 and 12. The 11-vertex parent edge mask is `33794763812586085`, and the root neighborhoods have masks `1063` and `1086`. The Lean proof checks that these data reconstruct the 13-vertex edge mask `80170988662189263503973`. [Checked graph construction and count](WeissTwoRootWitness.lean)

The proof uses the general two-root split. It first verifies the parent weight table and its 2,048-entry subset-convolution inverse. The integer packing uses ternary indices so that a digit at a subset index receives terms from disjoint subsets. The proof checks its coefficient bounds and all selected digits. It verifies the two single-root count tables by the same method. A dot product then gives the separated-root term 72,321,508, and the other term is 1,146,063,332. Their difference gives the result. [Two-root split and explanation](../two-root/README.md) · [Inverse check](WeissTwoRootWitnessInverseCheck.lean) · [Single-root table check](WeissTwoRootCountTables.lean) · [Final terms](WeissTwoRootWitnessSeparatedCount.lean)

Liuning Peng's December 27 release predates this witness and gives examples at orders thirteen through twenty. The checked order-thirteen graph lists in that release have edge counts 32 or 34. This certificate identifies one further isomorphism class by edge count. The infinitude question remains open. [Peng's fixed release](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean/tree/be4c25d12845574549aea962890ebb68bef687a0) · [Exact comparison](../catalogue-compares.log) · [Original question](https://mathoverflow.net/questions/516850)

## Replay

Use the pinned Lean 4.35.0 and Mathlib revisions listed in the two-root proof. Supply the absolute path to this directory from the pinned Lake environment.

```sh
lake env sh "$package/replay.sh"
```

To regenerate the four tables from this directory, run the following.

```sh
scratch=$(mktemp -d)
rustc --edition=2021 -D warnings -O -C overflow-checks=yes generate-witness-tables.rs -o "$scratch/generate"
"$scratch/generate" ../candidate.g6 "$scratch" > "$scratch/receipt.log"
cmp regenerated-witness.log "$scratch/receipt.log"
for name in Weights Inverse XCounts YCounts; do
  cmp "WeissTwoRootWitness$name.lean" "$scratch/WeissTwoRootWitness$name.lean"
done
```

Codex (GPT-6) found the witness, derived and formalized the two-root count, and checked the exact counts. The original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).


All sixteen certificate modules passed strict local checks against the same pinned imports. The final module separately passed `leanchecker`. The assembly initially timed out in the automatic integer cast tactic. The same statement then passed with a direct injectivity lemma for the cast. [Inverse replay](inverse-replay.log) · [First term replay](both-count-replay.log) · [Single-root table and second term replay](table-replay.log) · [Final witness replay](witness-replay.log)
